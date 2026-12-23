import Canon.HigherCat.UnderlyingEm
import Canon.Lemmas.Tangle.Higher.Point
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Lemmas.Tangle.Higher.Stabilize
import Canon.Tangle.Higher.Point

/-!
# The stabilisation of framed tangles

The linear inclusion of `ℝ^m` in `ℝ^(m+1)` as the hyperplane of vanishing last coordinate regards
a framed `k`-dimensional tangle in `ℝ^m × ℝ^k` as one in `ℝ^(m+1) × ℝ^k`.  This gives the functors
`HigherTangle.Tang.stabilisation m k` between the `(∞, k)`-categories `Tang m 0 k`.

The same inclusion acts on the deloopings `Tang 0 m k`: there the coordinates of `ℝ^m` are box
directions in which no tangle is cut, and the map lands in the restriction of `Tang 0 (m+1) k` to
the multi-indices with `⦋1⦌` in the new direction.  In this form it is a map of pointed deloopings,
along which monoidal functors out of tangles are restricted.

## Main definitions

* `HigherTangle.Tang.stabilisation m k`: the functor.
* `HigherTangle.skipNew m k`, `HigherTangle.insertSlot m k`: the old coordinates among the new
  ones.
* `HigherTangle.insertIntervals K I`: the intervals with the standard pair in the new direction.
* `HigherTangle.insertSet M`: a family put into the hyperplane of the old coordinates.
* `HigherTangle.TangSimplex.insertCoord σ`: the tangle with one more coordinate.
* `HigherTangle.Tang.stabilisationDelooped m k`: the map of deloopings.
-/

open CategoryTheory Simplicial ContinuousLinearMap

namespace HigherTangle

open HigherBord HigherCat

section Slots

variable (m k : ℕ)

/-- For a coordinate of `ℝ^(m+1) × ℝ^k`, the coordinate of `ℝ^m × ℝ^k` that it is, and `none` for
the new one, the last of `ℝ^(m+1)`. -/
def insertSlot : Fin (m + 1 + k) → Option (Fin (m + k)) :=
  Fin.addCases (Fin.lastCases none fun i => some (Fin.castAdd k i)) fun j => some (Fin.natAdd m j)

/-- The coordinates of `ℝ^m × ℝ^k` among those of `ℝ^(m+1) × ℝ^k`. -/
def skipNew : Fin (m + k) → Fin (m + 1 + k) :=
  Fin.addCases (fun i => Fin.castAdd k i.castSucc) (Fin.natAdd (m + 1))

/-- The new coordinate. -/
def newCoord : Fin (m + 1 + k) :=
  Fin.castAdd k (Fin.last m)

/-- Putting `⦋1⦌` in is selection along `insertSlot`. -/
theorem insertIndex_eq : insertIndex m k = selectIndex (insertSlot m k) :=
  rfl

variable {m k}

/-- An old coordinate is itself. -/
@[simp]
theorem insertSlot_skipNew (j : Fin (m + k)) : insertSlot m k (skipNew m k j) = some j := by
  induction j using Fin.addCases <;> simp [insertSlot, skipNew]

/-- The new coordinate is none of the old ones. -/
@[simp]
theorem insertSlot_newCoord : insertSlot m k (newCoord m k) = none := by
  simp [insertSlot, newCoord]

/-- Every coordinate is new or old. -/
theorem eq_newCoord_or_skipNew (i : Fin (m + 1 + k)) :
    i = newCoord m k ∨ ∃ j, i = skipNew m k j := by
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => exact Or.inl rfl
    | cast i => exact Or.inr ⟨Fin.castAdd k i, by simp [skipNew]⟩
  | right j => exact Or.inr ⟨Fin.natAdd m j, by simp [skipNew]⟩

/-- An old coordinate differs from the new one. -/
theorem skipNew_ne_newCoord (j : Fin (m + k)) : skipNew m k j ≠ newCoord m k := fun h => by
  have := congrArg (insertSlot m k) h
  simp at this

/-- A sum over the coordinates is the sum over the old ones and the value at the new one. -/
theorem sum_skipNew {M : Type*} [AddCommMonoid M] (f : Fin (m + 1 + k) → M) :
    ∑ i, f i = (∑ j, f (skipNew m k j)) + f (newCoord m k) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc, Fin.sum_univ_add (f := fun j => f (skipNew m k j))]
  simp only [skipNew, Fin.addCases_left, Fin.addCases_right, newCoord]
  abel

end Slots

section Intervals

variable {m k l : ℕ}

/-- The intervals of a direction that is an old one, or the standard pair for the new one. -/
noncomputable def insertAux (K : Fin (m + k) → SimplexCategory)
    (I : ∀ j, IntSimplex (K j).len l) : ∀ o : Option (Fin (m + k)),
      IntSimplex ((o.elim ((Functor.const _).obj ⦋1⦌)
        (Pi.eval fun _ : Fin (m + k) => SimplexCategory)).obj K).len l
  | none => standardIntervals 1 l
  | some j => I j

/-- The intervals with the standard pair in the new direction. -/
noncomputable def insertIntervals (K : Fin (m + k) → SimplexCategory)
    (I : ∀ j, IntSimplex (K j).len l) (i : Fin (m + 1 + k)) :
    IntSimplex (((insertIndex m k).obj K) i).len l :=
  insertAux K I (insertSlot m k i)

/-- The outer end points of the intervals in an old direction. -/
theorem insertAux_ends (K : Fin (m + k) → SimplexCategory) (I : ∀ j, IntSimplex (K j).len l)
    {o : Option (Fin (m + k))} {j : Fin (m + k)} (h : o = some j) (s : ExtSimplex l) :
    (insertAux K I o).a 0 s = (I j).a 0 s ∧
      (insertAux K I o).b (Fin.last _) s = (I j).b (Fin.last _) s := by
  subst h
  exact ⟨rfl, rfl⟩

/-- The outer end points of the intervals in the new direction. -/
theorem insertAux_ends_none (K : Fin (m + k) → SimplexCategory)
    (I : ∀ j, IntSimplex (K j).len l) {o : Option (Fin (m + k))} (h : o = none)
    (s : ExtSimplex l) :
    (insertAux K I o).a 0 s = -3 ∧ (insertAux K I o).b (Fin.last _) s = 3 := by
  subst h
  constructor <;> norm_num [insertAux, standardIntervals]

/-- No interval of the new direction contains `0`. -/
theorem not_zero_mem_insertAux (K : Fin (m + k) → SimplexCategory)
    (I : ∀ j, IntSimplex (K j).len l) {o : Option (Fin (m + k))} (h : o = none) (c) (s) :
    ¬ ((insertAux K I o).a c s ≤ 0 ∧ 0 ≤ (insertAux K I o).b c s) := by
  subst h
  exact not_zero_mem_standardIntervals c s

/-- An interval of an old direction is one of the given ones. -/
theorem exists_insertAux_eq (K : Fin (m + k) → SimplexCategory)
    (I : ∀ j, IntSimplex (K j).len l) {o : Option (Fin (m + k))} {j : Fin (m + k)}
    (h : o = some j) (c) : ∃ c' : Fin ((K j).len + 1), ∀ s,
      (insertAux K I o).a c s = (I j).a c' s ∧ (insertAux K I o).b c s = (I j).b c' s := by
  subst h
  exact ⟨c, fun _ => ⟨rfl, rfl⟩⟩

/-- The boxes of the intervals with the standard pair in the new direction. -/
theorem mem_boxFamily_insertIntervals (K : Fin (m + k) → SimplexCategory)
    (I : ∀ j, IntSimplex (K j).len l) (t : Fin (m + 1 + k) → ℝ) (s : ExtSimplex l) :
    (t, s) ∈ boxFamily (insertIntervals K I) ↔
      ((fun j => t (skipNew m k j)), s) ∈ boxFamily I ∧
        -3 < t (newCoord m k) ∧ t (newCoord m k) < 3 := by
  constructor
  · intro h
    refine ⟨fun j => ?_, ?_⟩
    · obtain ⟨h₁, h₂⟩ := insertAux_ends K I (insertSlot_skipNew j) s
      exact ⟨h₁ ▸ (h (skipNew m k j)).1, h₂ ▸ (h (skipNew m k j)).2⟩
    · obtain ⟨h₁, h₂⟩ := insertAux_ends_none K I (insertSlot_newCoord (m := m) (k := k)) s
      exact ⟨h₁ ▸ (h (newCoord m k)).1, h₂ ▸ (h (newCoord m k)).2⟩
  · rintro ⟨h, hn⟩ i
    rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩
    · obtain ⟨h₁, h₂⟩ := insertAux_ends_none K I (insertSlot_newCoord (m := m) (k := k)) s
      exact ⟨h₁.symm ▸ hn.1, h₂.symm ▸ hn.2⟩
    · obtain ⟨h₁, h₂⟩ := insertAux_ends K I (insertSlot_skipNew j) s
      exact ⟨h₁.symm ▸ (h j).1, h₂.symm ▸ (h j).2⟩

/-- The standard pair is natural in the intervals: selecting intervals commutes with it. -/
theorem insertAux_reindex {K K' : Fin (m + k) → SimplexCategory} (g : K' ⟶ K)
    (I : ∀ j, IntSimplex (K j).len l) (o : Option (Fin (m + k))) :
    insertAux K' (fun j => (I j).reindex (g j).toOrderHom) o =
      (insertAux K I o).reindex ((o.elim ((Functor.const _).obj ⦋1⦌)
        (Pi.eval fun _ : Fin (m + k) => SimplexCategory)).map g).toOrderHom := by
  cases o with
  | none => rfl
  | some j => rfl

/-- The standard pair is natural in the parameter. -/
theorem insertAux_spatial {l' : ℕ} (K : Fin (m + k) → SimplexCategory)
    (f : Fin (l' + 1) → Fin (l + 1)) (I : ∀ j, IntSimplex (K j).len l)
    (o : Option (Fin (m + k))) :
    insertAux K (fun j => (I j).spatial f) o = (insertAux K I o).spatial f := by
  cases o with
  | none => rfl
  | some j => rfl

end Intervals

section Coordinates

variable {r d l : ℕ} {m k : ℕ}

/-- A point with one more coordinate, with the new coordinate forgotten. -/
def dropNew (x : Total r (m + 1 + k) l) : Total r (m + k) l :=
  (x.1, fun j => x.2.1 (skipNew m k j), x.2.2)

/-- Forgetting the new coordinate, as a linear map. -/
def Ambient.dropNew (r m k l : ℕ) : Ambient r (m + 1 + k) l →L[ℝ] Ambient r (m + k) l :=
  (ContinuousLinearMap.id ℝ (Fin r → ℝ)).prodMap
    ((Pi.compRightL ℝ (fun _ => ℝ) (skipNew m k)).prodMap
      (ContinuousLinearMap.id ℝ (Fin (l + 1) → ℝ)))

/-- The new coordinate, as a linear functional. -/
def Ambient.newCoordL (r m k l : ℕ) : Ambient r (m + 1 + k) l →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (newCoord m k)).comp
    ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))

/-- Forgetting the new coordinate is continuous. -/
theorem continuous_dropNew : Continuous (dropNew (r := r) (m := m) (k := k) (l := l)) :=
  continuous_fst.prodMk ((continuous_pi fun j => (continuous_apply (skipNew m k j)).comp
    (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))

/-- The image in the ambient space of a family put into the hyperplane. -/
theorem image_dropNew_preimage (M : Set (Total r (m + k) l)) :
    Total.toAmbient '' {x : Total r (m + 1 + k) l | dropNew x ∈ M ∧ x.2.1 (newCoord m k) = 0} =
      Ambient.dropNew r m k l ⁻¹' (Total.toAmbient '' M) ∩
        {e | Ambient.newCoordL r m k l e = 0} := by
  ext e
  constructor
  · rintro ⟨x, ⟨hx, hx0⟩, rfl⟩
    exact ⟨⟨dropNew x, hx, rfl⟩, hx0⟩
  · rintro ⟨⟨y, hy, hye⟩, he0⟩
    have h1 : y.1 = e.1 := congrArg Prod.fst hye
    have h2 : y.2.1 = fun j => e.2.1 (skipNew m k j) := congrArg (fun z => z.2.1) hye
    have h3 : y.2.2.1 = e.2.2 := congrArg (fun z => z.2.2) hye
    refine ⟨(e.1, e.2.1, y.2.2), ⟨?_, he0⟩, Prod.ext rfl (Prod.ext rfl h3)⟩
    have : dropNew (e.1, e.2.1, y.2.2) = y := Prod.ext h1.symm (Prod.ext h2.symm rfl)
    exact this ▸ hy

/-- Submersivity is kept when the coordinate is put in. -/
theorem isSubmersiveOnAt_dropNew {c : ℕ} {M : Set (Total r (m + k) l)} {G : Type*}
    [AddCommGroup G] [Module ℝ G] {p : Ambient r (m + k) l →ₗ[ℝ] G} {T : Submodule ℝ G}
    {x : Total r (m + 1 + k) l}
    (h : IsSubmersiveOnAt c (Total.toAmbient '' M) p T (dropNew x).toAmbient)
    (hx0 : x.2.1 (newCoord m k) = 0) :
    IsSubmersiveOnAt c
      (Total.toAmbient '' {x : Total r (m + 1 + k) l | dropNew x ∈ M ∧ x.2.1 (newCoord m k) = 0})
      (p.comp (Ambient.dropNew r m k l : Ambient r (m + 1 + k) l →ₗ[ℝ] Ambient r (m + k) l)) T
      x.toAmbient := by
  rw [image_dropNew_preimage]
  refine IsSubmersiveOnAt.preimage_inter_ker (Ambient.dropNew r m k l)
    (Ambient.newCoordL r m k l)
    (fun e => (e.1, fun i => (insertSlot m k i).elim 0 e.2.1, e.2.2)) (fun e => ?_) (fun e => ?_)
    (u := (0, Pi.single (newCoord m k) 1, 0)) ?_ ?_ ?_ h
    (by simpa [Ambient.newCoordL, Total.toAmbient] using hx0)
  · refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    simp [Ambient.dropNew]
  · simp [Ambient.newCoordL]
  · refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
    simp [Ambient.dropNew, skipNew_ne_newCoord]
  · simp [Ambient.newCoordL]
  · rw [finrank_ambient, finrank_ambient]
    omega

end Coordinates

section Euclidean

variable (r m k : ℕ)

/-- The inclusion of `ℝ^r × ℝ^(m+k)` in `ℝ^r × ℝ^(m+1+k)` as the vectors with vanishing new
coordinate, a linear isometric embedding. -/
noncomputable def inclNew :
    EuclideanSpace ℝ (Fin r ⊕ Fin (m + k)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k)) where
  toFun v := WithLp.toLp 2
    (Sum.elim (fun i => v (Sum.inl i)) fun i => (insertSlot m k i).elim 0 fun j => v (Sum.inr j))
  map_add' a b := by
    ext i
    rcases i with i | i
    · simp
    · rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩ <;> simp
  map_smul' c a := by
    ext i
    rcases i with i | i
    · simp
    · rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩ <;> simp
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, sum_skipNew]
    simp

/-- The unit vector of the new coordinate. -/
noncomputable def newVec : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k)) :=
  EuclideanSpace.single (Sum.inr (newCoord m k)) 1

/-- Forgetting the new coordinate of a vector. -/
noncomputable def dropNewVec (w : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k))) :
    EuclideanSpace ℝ (Fin r ⊕ Fin (m + k)) :=
  WithLp.toLp 2 (Sum.elim (fun i => w (Sum.inl i)) fun j => w (Sum.inr (skipNew m k j)))

variable {r m k}

/-- The vector of the new coordinate is a unit vector. -/
theorem norm_newVec : ‖newVec r m k‖ = 1 := by
  simp [newVec]

/-- The inner product with the vector of the new coordinate is the new coordinate. -/
theorem inner_newVec (w : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k))) :
    inner ℝ (newVec r m k) w = w (Sum.inr (newCoord m k)) := by
  simp [newVec, EuclideanSpace.inner_single_left]

/-- The adjoint of the inclusion forgets the new coordinate. -/
theorem adjoint_inclNew (w : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k))) :
    adjoint (inclNew r m k).toContinuousLinearMap w = dropNewVec r m k w := by
  refine ext_inner_left ℝ fun z => ?_
  rw [adjoint_inner_right]
  change inner ℝ (inclNew r m k z) w = _
  simp only [PiLp.inner_apply, Fintype.sum_sum_type, sum_skipNew]
  simp [inclNew, dropNewVec]

/-- The adjoint of the inclusion kills the vector of the new coordinate. -/
theorem adjoint_inclNew_newVec :
    adjoint (inclNew r m k).toContinuousLinearMap (newVec r m k) = 0 := by
  rw [adjoint_inclNew]
  ext i
  rcases i with i | j <;> simp [dropNewVec, newVec, skipNew_ne_newCoord]

/-- A vector is the image of the vector of its old coordinates plus a multiple of the new one. -/
theorem self_eq_inclNew_add (w : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k))) :
    w = inclNew r m k (dropNewVec r m k w) +
      w (Sum.inr (newCoord m k)) • newVec r m k := by
  ext i
  rcases i with i | i
  · simp [inclNew, dropNewVec, newVec]
  · rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩ <;>
      simp [inclNew, dropNewVec, newVec, skipNew_ne_newCoord]

/-- The base plane with the new coordinate is spanned by the old one and the new coordinate. -/
theorem basePlane_insert (r m k : ℕ) :
    basePlane r (m + 1) k =
      (basePlane r m k).map (inclNew r m k).toLinearMap ⊔ ℝ ∙ newVec r m k := by
  apply le_antisymm
  · intro w hw
    rw [self_eq_inclNew_add w]
    refine Submodule.add_mem_sup ⟨dropNewVec r m k w, fun j => ?_, rfl⟩
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    simpa [dropNewVec, skipNew] using hw j
  · refine sup_le ?_ ?_
    · rintro _ ⟨v, hv, rfl⟩ j
      simpa [inclNew, insertSlot] using hv j
    · rw [Submodule.span_singleton_le_iff_mem]
      intro j
      have : Fin.natAdd (m + 1) j ≠ newCoord m k := fun h => by
        have := congrArg Fin.val h
        simp [newCoord] at this
        omega
      simp [newVec, this]

/-- The fibres of a family put into the hyperplane. -/
theorem fibre_insert {l : ℕ} (M : Set (Total r (m + k) l)) (s : ExtSimplex l) :
    fibre {x : Total r (m + 1 + k) l | dropNew x ∈ M ∧ x.2.1 (newCoord m k) = 0} s =
      adjoint (inclNew r m k).toContinuousLinearMap ⁻¹' fibre M s ∩
        {y | inner ℝ (newVec r m k) y = 0} := by
  ext v
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, adjoint_inclNew,
    inner_newVec]
  rfl

end Euclidean

section Simplex

variable {r m k l : ℕ} {K : Fin (m + k) → SimplexCategory}

/-- The manifold of a simplex with one more coordinate. -/
def insertSet (M : Set (Total r (m + k) l)) : Set (Total r (m + 1 + k) l) :=
  {x | dropNew x ∈ M ∧ x.2.1 (newCoord m k) = 0}

/-- The projection to the last coordinates from a given one on, with the new coordinate there. -/
def castCutProj (l : ℕ) (i : Fin k) :
    ({j : Fin (m + k) // Fin.natAdd m i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) →ₗ[ℝ]
      ({j : Fin (m + 1 + k) // Fin.natAdd (m + 1) i ≤ j} → ℝ) × (Fin (l + 1) → ℝ) :=
  ((LinearMap.pi fun j => LinearMap.proj
    (⟨⟨(j.1 : ℕ) - 1, by
      have := Fin.le_def.1 j.2
      simp only [Fin.val_natAdd] at this
      omega⟩, by
      have := Fin.le_def.1 j.2
      simp only [Fin.val_natAdd] at this
      simp only [Fin.le_def, Fin.val_natAdd]
      omega⟩ : {j : Fin (m + k) // Fin.natAdd m i ≤ j})).prodMap LinearMap.id)

/-- A family with the new coordinate is bounded in `ℝ^r`. -/
theorem isBounded_insertSet {M : Set (Total r (m + k) l)}
    (h : Bornology.IsBounded (Prod.fst '' M)) :
    Bornology.IsBounded (Prod.fst '' insertSet M) :=
  h.subset (Set.image_subset_iff.2 fun x hx => ⟨dropNew x, hx.1, rfl⟩)

/-- A family with the new coordinate is closed in the family of boxes. -/
theorem isClosed_insertSet (σ : TangSimplex r m k (fun i => (K i).len) l)
    (x : Total r (m + 1 + k) l) (hx : x ∈ closure (insertSet σ.M))
    (hbox : x.2 ∈ boxFamily (insertIntervals K σ.I)) : x ∈ insertSet σ.M := by
  have h1 : dropNew x ∈ closure σ.M :=
    continuous_dropNew.closure_preimage_subset σ.M (closure_mono (fun y hy => hy.1) hx)
  have h2 : x.2.1 (newCoord m k) = 0 :=
    closure_minimal (fun y hy => hy.2)
      (isClosed_eq ((continuous_apply (newCoord m k)).comp
        (continuous_fst.comp continuous_snd)) continuous_const) hx
  exact ⟨σ.isClosed _ h1 ((mem_boxFamily_insertIntervals K σ.I x.2.1 x.2.2).1 hbox).1, h2⟩

end Simplex

section Tangles

variable {r m k l : ℕ} {K : Fin (m + k) → SimplexCategory}

/-- The simplex of bordisms with one more direction, in which it is the standard hyperplane. -/
noncomputable def insertCoordBord (σ : TangSimplex r m k (fun i => (K i).len) l) :
    PBordSimplex r k (m + 1 + k) (fun i => (((insertIndex m k).obj K) i).len) l where
  I := insertIntervals K σ.I
  M := insertSet σ.M
  subset_box x hx := (mem_boxFamily_insertIntervals K σ.I x.2.1 x.2.2).2
    ⟨σ.subset_box _ hx.1, by rw [hx.2]; norm_num, by rw [hx.2]; norm_num⟩
  isBounded := isBounded_insertSet σ.isBounded
  isClosed := isClosed_insertSet σ
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded (isBounded_insertSet σ.isBounded)
    (isClosed_insertSet σ) hK hKc
  submersion x hx := isSubmersiveOnAt_dropNew (σ.submersion _ hx.1) hx.2
  cut_submersive i c x hx h1 h2 := by
    rcases eq_newCoord_or_skipNew i with rfl | ⟨j, rfl⟩
    · rw [hx.2] at h1 h2
      exact absurd ⟨h1, h2⟩
        (not_zero_mem_insertAux K σ.I (insertSlot_newCoord (m := m) (k := k)) c x.2.2)
    obtain ⟨c', hc'⟩ := exists_insertAux_eq K σ.I (insertSlot_skipNew j) c
    have h1' : (σ.I j).a c' x.2.2 ≤ x.2.1 (skipNew m k j) := ((hc' x.2.2).1).symm.trans_le h1
    have h2' : x.2.1 (skipNew m k j) ≤ (σ.I j).b c' x.2.2 := h2.trans_eq (hc' x.2.2).2
    induction j using Fin.addCases with
    | left a => exact absurd ⟨h1', h2'⟩ (σ.not_mem_interval _ (by simp) c' hx.1)
    | right a =>
      have hs : skipNew m k (Fin.natAdd m a) = Fin.natAdd (m + 1) a := by simp [skipNew]
      rw [hs]
      have hq := (isSubmersiveOnAt_dropNew (σ.cut_submersive _ c' _ hx.1 h1' h2') hx.2).mono
        (castCutProj l a) (T' := Submodule.prod ⊤ (simplexDirection l))
        (hq' := fun _ hv => ⟨trivial, hv.2⟩) fun w hw => by
          refine ⟨(fun j => w.1 ⟨⟨(j.1 : ℕ) + 1, by omega⟩, ?_⟩, w.2), ⟨trivial, hw.2⟩,
            Prod.ext (funext fun j => congrArg w.1 (Subtype.ext (Fin.ext ?_))) rfl⟩
          · have := Fin.le_def.1 j.2
            simp only [Fin.val_natAdd] at this
            simp only [Fin.le_def, Fin.val_natAdd]
            omega
          · have := Fin.le_def.1 j.2
            simp only [Fin.val_natAdd] at this
            change (j.1 : ℕ) - 1 + 1 = j.1
            omega
      have he : (castCutProj l a).comp ((cutProj r (m + k) l (Fin.natAdd m a)).comp
          (Ambient.dropNew r m k l : Ambient r (m + 1 + k) l →ₗ[ℝ] Ambient r (m + k) l)) =
          cutProj r (m + 1 + k) l (Fin.natAdd (m + 1) a) := by
        refine LinearMap.ext fun e => Prod.ext (funext fun j => congrArg e.2.1 (Fin.ext ?_)) rfl
        obtain ⟨⟨v, hv⟩, hj⟩ := j
        have hj' := Fin.le_def.1 hj
        simp only [Fin.val_natAdd] at hj'
        simp only [skipNew, Fin.addCases]
        rw [dif_neg (by omega)]
        simp only [eq_rec_constant, Fin.val_natAdd, Fin.subNat, Fin.val_cast]
        omega
      exact he ▸ hq

/-- A simplex of framed tangles in `ℝ^r × ℝ^m × ℝ^k`, regarded as one in `ℝ^r × ℝ^(m+1) × ℝ^k`
lying in the hyperplane of the old coordinates: the new direction carries the standard intervals
and the planes of the homotopy are enlarged by the new coordinate line. -/
noncomputable def TangSimplex.insertCoord (σ : TangSimplex r m k (fun i => (K i).len) l) :
    TangSimplex r (m + 1) k (fun i => (((insertIndex m k).obj K) i).len) l where
  toPBordSimplex := insertCoordBord σ
  framing s := (σ.framing s).hyperplane (inclNew r m k) norm_newVec adjoint_inclNew_newVec rfl
    (fibre_insert σ.M s) (basePlane_insert r m k)
  continuous_framing := by
    have h1 : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (m + 1 + k)) ×
        ExtSimplex l // q.1 ∈ fibre (insertCoordBord σ).M q.2} × unitInterval =>
        ((⟨(adjoint (inclNew r m k).toContinuousLinearMap p.1.1.1, p.1.1.2),
          ((fibre_insert σ.M p.1.1.2).subset p.1.2).1⟩ :
            {q : EuclideanSpace ℝ (Fin r ⊕ Fin (m + k)) × ExtSimplex l // q.1 ∈ fibre σ.M q.2}),
          p.2) :=
      (Continuous.subtype_mk (((adjoint (inclNew r m k).toContinuousLinearMap).continuous.comp
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) _).prodMk
            continuous_snd
    exact Continuous.subtype_mk ((StarProjection.continuous_mapAddLine _ _).comp
      (continuous_subtype_val.comp (σ.continuous_framing.comp h1))) _

/-- Putting a coordinate in commutes with the spatial structure maps. -/
theorem TangSimplex.insertCoord_spatial {l' : ℕ} (f : Fin (l' + 1) → Fin (l + 1))
    (σ : TangSimplex r m k (fun i => (K i).len) l) :
    (σ.spatial f).insertCoord = σ.insertCoord.spatial f :=
  TangSimplex.ext_framing
    (PBordSimplex.ext (funext fun i => insertAux_spatial K f σ.I (insertSlot m k i)) rfl)
    fun _ _ _ _ _ => rfl

/-- Putting a coordinate in commutes with the simplicial structure maps. -/
theorem TangSimplex.insertCoord_reindex {K' : Fin (m + k) → SimplexCategory} (g : K' ⟶ K)
    (σ : TangSimplex r m k (fun i => (K i).len) l) :
    (σ.reindex fun i => (g i).toOrderHom).insertCoord =
      σ.insertCoord.reindex fun i => (((insertIndex m k).map g) i).toOrderHom := by
  have hI : insertIntervals K' (fun j => (σ.I j).reindex (g j).toOrderHom) =
      fun i => (insertIntervals K σ.I i).reindex (((insertIndex m k).map g) i).toOrderHom :=
    funext fun i => insertAux_reindex g σ.I (insertSlot m k i)
  refine TangSimplex.ext_framing (PBordSimplex.ext hI ?_) fun _ _ _ _ _ => rfl
  show insertSet (σ.M ∩ Prod.snd ⁻¹' boxFamily fun i => (σ.I i).reindex (g i).toOrderHom) =
    insertSet σ.M ∩ Prod.snd ⁻¹' boxFamily fun i =>
      (insertIntervals K σ.I i).reindex (((insertIndex m k).map g) i).toOrderHom
  ext x
  refine ⟨fun ⟨⟨hx, hb⟩, h0⟩ => ⟨⟨hx, h0⟩, ?_⟩, fun ⟨⟨hx, h0⟩, hb⟩ => ⟨⟨hx, ?_⟩, h0⟩⟩
  · rw [Set.mem_preimage, ← hI]
    exact (mem_boxFamily_insertIntervals K' _ x.2.1 x.2.2).2
      ⟨hb, by rw [h0]; norm_num, by rw [h0]; norm_num⟩
  · rw [Set.mem_preimage, ← hI] at hb
    exact ((mem_boxFamily_insertIntervals K' _ x.2.1 x.2.2).1 hb).1

end Tangles

/-- The stabilisation functor of framed `k`-dimensional tangles, from the `(∞, k)`-category of
those in `ℝ^m × ℝ^k` to that of those in `ℝ^(m+1) × ℝ^k`.  It keeps the intervals of the `k`
directions, places the manifold in the hyperplane where the last coordinate of `ℝ^(m+1)`
vanishes, and adds the line of that coordinate to every plane of the framing, so that the
homotopy runs from the new Gauss plane to the new base plane.

See more: lurie-classification-tft-cobordism-hypothesis p.105
Convention: n - k is written m and Tang_{k,k+m} is `Tang m 0 k`; the linear inclusion is that of the first m coordinates. -/
noncomputable def Tang.stabilisation (m k : ℕ) : Tang m 0 k ⟶ Tang (m + 1) 0 k where
  app K :=
    { app := fun _ => TypeCat.ofHom TangSimplex.stabilize
      naturality := fun L L' f => by
        ext σ : 3
        exact TangSimplex.stabilize_spatial f.unop.toOrderHom σ }
  naturality K K' g := by
    ext L σ : 4
    exact TangSimplex.stabilize_reindex (fun i => (g.unop i).toOrderHom) σ

/-- The inclusion of `ℝ^m` in `ℝ^(m+1)` on the deloopings, from that of the framed `k`-dimensional
tangles in `ℝ^m × ℝ^k` to the levels of that of `ℝ^(m+1) × ℝ^k` with an entry `⦋1⦌` for the new
direction.  A family of tangles is regarded as lying in the hyperplane where the new coordinate,
the last of `ℝ^(m+1)`, vanishes, between the two standard intervals `[-3, -1]` and `[1, 3]` of
that direction; each plane of the framing is enlarged by the new coordinate line.

See more: lurie-classification-tft-cobordism-hypothesis p.107
See more: lurie-classification-tft-cobordism-hypothesis p.105
See more: lurie-classification-tft-cobordism-hypothesis p.106
Convention: Tang_{k,k+m} in the form of Remark 4.4.6, its delooping `Tang 0 m k` (Theorem 4.4.7). Loops of the next delooping in the new direction are its levels with ⦋1⦌ there, as those with ⦋0⦌ hold only empty tangles; that is the target. The two new intervals are standard around 0. -/
noncomputable def Tang.stabilisationDelooped (m k : ℕ) :
    Tang 0 m k ⟶ (insertIndex m k).op ⋙ Tang 0 (m + 1) k where
  app K :=
    { app := fun _ => TypeCat.ofHom fun σ => TangSimplex.insertCoord (K := K.unop) σ
      naturality := fun L L' f => by
        ext σ : 3
        exact TangSimplex.insertCoord_spatial (K := K.unop) f.unop.toOrderHom σ }
  naturality K K' g := by
    ext L σ : 4
    exact TangSimplex.insertCoord_reindex g.unop σ

end HigherTangle
