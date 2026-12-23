/-
The frozen sums of a triangulated cobordism as sums with weights at the middles.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.RelativeMoves.Coefficient
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.EndMatch
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.CollapsedSigns
import Canon.TuraevViro.ExtendedTheory.Proofs.Invariance.MiddleSum

/-!
# The frozen sum in terms of points of the collapsed cobordism

The states that the data of the two surfaces prescribe sit at the middles of the triangles of
these surfaces, pushed into the collapsed cobordism by the two collars.  The weight of states
that they give at the points of the collapsed cobordism is one off the two ends and does not see
the triangulation of the cobordism.  The frozen sum is the sum with this weight at the middles.

## Main definitions

* `ShortProofs.TVInvariance.middle`: the middle of a triangle.
* `ShortProofs.TVInvariance.endsWeight`: the weight given by the data of the two surfaces.

## Main results

* `ShortProofs.TVInvariance.endsWeight_eq_one`: the weight is one off the two ends.
* `ShortProofs.TVInvariance.frozenSum_eq_middleSum`: the frozen sum is the sum at the middles.
-/

universe w v u

noncomputable section

namespace ShortProofs.TVInvariance

open CategoryTheory MonoidalCategory TensorCat StateSum TuraevViro PreAbstractSimplicialComplex
open Function Set ShortProofs.TuraevViroRelative
open DefectTQFT (signedTuples push_signedTuples_vertex_comp)
open Canon.Stellar (push)
open scoped Classical

section Middle

variable {X : Type} [TopologicalSpace X] (T : TriangulationB X)

/-- The middle of a triangle of a triangulation. -/
def middle (a : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) : X :=
  T.toHomeomorph ⟨stdSimplex.map ![a.1.1, a.1.2.1, a.1.2.2] stdSimplex.barycenter,
    T.complex.map_mem_realization _ a.2.2.2 (fun j => by fin_cases j <;> simp) _⟩

/-- Two triangles with one middle are one triangle. -/
theorem middle_injective : Injective (middle T) := by
  intro a b h
  set g := ![a.1.1, a.1.2.1, a.1.2.2] with hg
  set g' := ![b.1.1, b.1.2.1, b.1.2.2] with hg'
  have hpos : ∀ (f : Fin 3 → Fin T.numVertices) (x : Fin T.numVertices),
      (stdSimplex.map f (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)) :
        Fin T.numVertices → ℝ) x ≠ 0 ↔ x ∈ Finset.univ.image f := by
    intro f x
    simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    constructor
    · intro hx
      obtain ⟨i, hi, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, (Finset.mem_filter.1 hi).2⟩
    · intro hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      refine (Finset.sum_pos (fun j _ => ?_) ⟨i, by simp⟩).ne'
      show (0 : ℝ) < (stdSimplex.barycenter : stdSimplex ℝ (Fin 3)).val j
      simp [stdSimplex.barycenter_apply]
  have hz := congrArg Subtype.val (T.toHomeomorph.injective h)
  have him : Finset.univ.image g = Finset.univ.image g' := by
    ext x
    rw [← hpos, ← hpos]
    exact iff_of_eq (congrArg (· ≠ 0) (congrFun hz x))
  have hmono : StrictMono g ∧ StrictMono g' := ⟨Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i; exacts [a.2.1, a.2.2.1], Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i; exacts [b.2.1, b.2.2.1]⟩
  have hgg : g = g' := (hmono.1.range_inj hmono.2).1 (by
    simpa using congrArg (fun s : Finset _ => (s : Set (Fin T.numVertices))) him)
  exact Subtype.ext (Prod.ext (congrFun hgg 0)
    (Prod.ext (congrFun hgg 1) (congrFun hgg 2)))

/-- The weight of a triangle is the weight at its middle. -/
theorem middleWeight_middle {k I₀ : Type*} [Field k] (w : X → I₀ → k)
    (a : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    middleWeight T w a.1.1 a.1.2.1 a.1.2.2 = w (middle T a) :=
  funext fun _ => dif_pos a.2.2.2

end Middle

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {N : BordismB.ClosedOrientedManifold 1}
  {S S' : BordismB (BordismB.ClosedOrientedManifold.empty 1) N} {reversed : Bool} {ι : Type}
  {p : ι → N.carrier}

/-- The weight of states at the points of the collapsed cobordism that the data `β` of the two
surfaces prescribe: at the middle of a triangle of a surface only its state has weight one. -/
def endsWeight (W : BordismB.TwoBordism S S') (T : SurfaceTriangulation reversed S p)
    (T' : SurfaceTriangulation reversed S' p)
    (β : EndState k C T.triangulation.complex.toPreAbstractSimplicialComplex ×
      EndState k C T'.triangulation.complex.toPreAbstractSimplicialComplex)
    (x : W.Collapsed) (i : StateIndex k C) : k :=
  (∏ᶠ a, if Quot.mk _ (W.sourceCollar (start, middle T.triangulation a)) = x then
      (if i = stateIndex k β.1.1 a (β.1.2 a) then 1 else 0) else 1) *
    ∏ᶠ a, if Quot.mk _ (W.targetCollar (start, middle T'.triangulation a)) = x then
      (if i = stateIndex k β.2.1 a (β.2.2 a) then 1 else 0) else 1

variable {W : BordismB.TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p}

/-- **The weight is one off the two ends.** -/
theorem endsWeight_eq_one
    (β : EndState k C T.triangulation.complex.toPreAbstractSimplicialComplex ×
      EndState k C T'.triangulation.complex.toPreAbstractSimplicialComplex)
    {x : W.Collapsed} (hx : x ∉ ends W) (i : StateIndex k C) :
    endsWeight k W T T' β x i = 1 := by
  unfold endsWeight
  rw [finprod_eq_one_of_forall_eq_one fun a => if_neg fun h =>
      hx (Or.inl ⟨middle T.triangulation a, h⟩),
    finprod_eq_one_of_forall_eq_one fun a => if_neg fun h =>
      hx (Or.inr ⟨middle T'.triangulation a, h⟩), one_mul]

variable (K : CobordismTriangulation W T T')

/-- The middle of the image of a triangle of the source is the image of its middle. -/
theorem middle_mapTriangle_source
    (a : T.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    middle K.triangulation (RelativeComplex.mapTriangle K.relative.source
        K.relative.source_strictMono K.relative.image_source_mem a) =
      Quot.mk _ (W.sourceCollar (start, middle T.triangulation a)) := by
  refine toHomeomorph_eq_source K _ ?_
  rw [stdSimplex.map_comp_apply]
  refine congrArg (fun g => (stdSimplex.map g stdSimplex.barycenter :
    Fin K.triangulation.numVertices → ℝ)) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- The middle of the image of a triangle of the target is the image of its middle. -/
theorem middle_mapTriangle_target
    (a : T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    middle K.triangulation (RelativeComplex.mapTriangle K.relative.target
        K.relative.target_strictMono K.relative.image_target_mem a) =
      Quot.mk _ (W.targetCollar (start, middle T'.triangulation a)) := by
  refine toHomeomorph_eq_target K _ ?_
  rw [stdSimplex.map_comp_apply]
  refine congrArg (fun g => (stdSimplex.map g stdSimplex.barycenter :
    Fin K.triangulation.numVertices → ℝ)) (funext fun i => ?_)
  fin_cases i <;> rfl

/-- On the triangles of a triangulated cobordism the weight at the middles freezes the states of
the two surfaces. -/
theorem frozenWeight_eq_endsWeight
    (β : EndState k C T.triangulation.complex.toPreAbstractSimplicialComplex ×
      EndState k C T'.triangulation.complex.toPreAbstractSimplicialComplex)
    (t : K.triangulation.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    frozenWeight k K.relative β (t.1.1 : ℕ) (t.1.2.1 : ℕ) (t.1.2.2 : ℕ) =
      endsWeight k W T T' β (middle K.triangulation t) := by
  funext i
  unfold frozenWeight endsWeight endWeight
  refine congrArg₂ (· * ·) (finprod_congr fun a => if_congr ?_ rfl rfl)
    (finprod_congr fun a => if_congr ?_ rfl rfl)
  · rw [← middle_mapTriangle_source K a, (middle_injective _).eq_iff]
    simp only [Prod.mk.injEq, Fin.val_inj]
    exact ⟨fun h => Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)),
      fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩
  · rw [← middle_mapTriangle_target K a, (middle_injective _).eq_iff]
    simp only [Prod.mk.injEq, Fin.val_inj]
    exact ⟨fun h => Subtype.ext (Prod.ext h.1 (Prod.ext h.2.1 h.2.2)),
      fun h => by subst h; exact ⟨rfl, rfl, rfl⟩⟩

variable [Fintype (TensorCat.SimpleClass C)]

/-- **The frozen sum is the sum with the weight of the data at the middles.** -/
theorem frozenSum_eq_middleSum
    (M : LabelModel.{w, u, u, v} k (TensorCat.SimpleClass C) (StateIndex k C))
    (β : EndState k C T.triangulation.complex.toPreAbstractSimplicialComplex ×
      EndState k C T'.triangulation.complex.toPreAbstractSimplicialComplex) :
    frozenSum k K.relative M β =
      middleSum M (PivotalCategoryB.categoryDim k fun i : TensorCat.SimpleClass C => i.out)
        (endsWeight k W T T' β) K.triangulation (positiveSign K) (fun _ _ => PUnit.unit) := by
  have hf : IsOrdEmbedding (fun x : Fin K.triangulation.numVertices => (x : ℕ))
      K.triangulation.complex.toPreAbstractSimplicialComplex
      (K.triangulation.complex.toPreAbstractSimplicialComplex.map fun x => (x : ℕ)) :=
    ⟨Fin.val_injective, fun _ _ h _ => h, fun s hs => mem_faces_map.2 ⟨s, hs, rfl⟩⟩
  unfold frozenSum middleSum
  refine congrArg _ (positionalSum_eq_of_forall_exists_image hf (fun t ht => mem_faces_map.1 ht)
    (fun σ => ?_) (fun _ => rfl) fun t => (frozenWeight_eq_endsWeight k K β t).trans
      (middleWeight_middle _ _ t).symm)
  let s : K.triangulation.Simplex 3 := ⟨σ.verts, σ.2.2.2.2, by
    rw [← OrdTetrahedron.image_toFun, Finset.card_image_of_injective _ σ.toFun_injective]
    rfl⟩
  have hv : σ.toFun = s.vertex := Finset.orderEmbOfFin_unique s.2.2
    (fun i => (OrdTetrahedron.image_toFun σ).le (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i; exacts [σ.2.1, σ.2.2.1, σ.2.2.2.1])
  rw [toFun_mem_signedOrderings_iff_push ⟨K.triangulation, Fin.valEmbedding⟩ (positiveSign K) σ,
    hv, show push (Fin.valEmbedding : Fin K.triangulation.numVertices ↪ ℕ)
        (signedTuples K.triangulation (positiveSign K)) (Fin.valEmbedding ∘ s.vertex) =
        (positiveSign K s : ℤ) by
      simpa using push_signedTuples_vertex_comp (φ := (Fin.valEmbedding :
        Fin K.triangulation.numVertices ↪ ℕ)) (ε := positiveSign K) s 1, positiveSign]
  have hiff : ((fun x : Fin K.triangulation.numVertices => (x : ℕ)) ∘ s.vertex) ∈
      {v : Fin 4 → ℕ | ∃ w, w ∉ {s | K.triangulation.IsPositiveOrderingOver
        (orientBy reversed W.orientation) (Quot.mk _) s} ∧ (fun i => ((w i : Fin _) : ℕ)) = v} ↔
      ¬K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _)
        s.vertex := by
    refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨w, hw, hwσ⟩
    obtain rfl : w = s.vertex := funext fun i => Fin.val_injective (congrFun hwσ i)
    exact hw
  rw [hiff]
  split_ifs with h <;> simp [h]

end ShortProofs.TVInvariance
