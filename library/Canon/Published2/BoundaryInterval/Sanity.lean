import Canon.Published2.BoundaryInterval
import Canon.AlgebraicTopology.FactorizationHomology.GluingPattern.Surface
import Canon.FactorizationHomology.Collar.Sanity
import Canon.FactorizationHomology.PunctureLoop
import Canon.Lemmas.FactorizationHomology.PunctureLift

/-!
# Tests of marked boundary intervals

* Examples: the disc has a marked interval (`disc`, `exists_beyond`), and so have the surface of a
  gluing pattern (`gluingPattern`) and every surface with a puncture, at the puncture
  (`exists_of_puncture`).
* Non-examples: an embedded disc beyond which, or beyond whose ends, the surface continues is no
  collar of an interval (`not_exists_negExp`, `not_exists_id_negExp`).  A closed surface has no
  marked interval (`isEmpty_of_compactSpace`).
* The use of the interval: an isotopy pushes the surface off a disc embedded in the collar
  (`exists_pushOff`), so that discs can be attached along the interval.
* The intervals through which factorization homology is a module category are marked intervals
  (`exists_of_isIntervalModuleOf`).
-/

namespace Published2.BoundaryInterval.Sanity

noncomputable section

universe u w

open CategoryTheory MonoidalCategory FactorizationHomology IncreasingMap

variable {S : FactorizationHomology.Surface.{u} false}

/-! ### Examples -/

/-- **Example.**  The disc with an interval at its end. -/
def disc : BoundaryInterval (FactorizationHomology.Surface.plane.{u} false) :=
  ⟨𝟙 _, Surface.isProperAtEnd_id⟩

/-- **Example.**  The surface of a gluing pattern with its marked interval. -/
def gluingPattern {n : ℕ} (P : _root_.Surface.GluingPattern n) :
    BoundaryInterval (GluingPattern.markedInterval.{u} P).1 :=
  ⟨(GluingPattern.markedInterval P).2, GluingPattern.isProperAtEnd_collarHom P⟩

/-- **Example.**  The end of the plane is also marked by the half-plane `2 < x`: a collar need not
cover its surface. -/
theorem exists_beyond :
    ∃ I : BoundaryInterval (FactorizationHomology.Surface.plane.{u} false),
      I.collar = FactorizationHomology.Surface.planeProd beyond IncreasingMap.id :=
  ⟨⟨_, Surface.isProperAtEnd_planeProd_beyond⟩, rfl⟩

/-- **Example.**  An interval at the puncture of a surface `S'` with one point removed. -/
theorem exists_of_puncture {S' : FactorizationHomology.Surface.{u} false}
    {e : FactorizationHomology.Surface.plane.{u} false ⟶ S} {j : S' ⟶ S}
    {c : FactorizationHomology.Surface.plane.{u} false ⟶ S'}
    (h : FactorizationHomology.Surface.IsPlaneBesidePuncture e j c) :
    ∃ I : BoundaryInterval S', I.collar = c :=
  ⟨⟨c, Surface.isProperAtEnd_of_comp_eq h.1 h.2⟩, rfl⟩

/-! ### Non-examples -/

/-- **Non-example.**  The embedding `(x, y) ↦ (-exp (-x), y)` of the plane onto the half-plane
`x < 0`: the plane continues beyond the line `x = 0`. -/
theorem not_exists_negExp :
    ¬ ∃ I : BoundaryInterval (FactorizationHomology.Surface.plane.{u} false),
      I.collar = FactorizationHomology.Surface.planeProd negExp IncreasingMap.id :=
  fun ⟨I, h⟩ => Surface.not_isProperAtEnd_planeProd_negExp (h ▸ I.isProperAtEnd)

/-- **Non-example.**  The embedding `(x, y) ↦ (x, -exp (-y))` of the plane onto the half-plane
`y < 0`: the plane continues beyond an end of the interval. -/
theorem not_exists_id_negExp :
    ¬ ∃ I : BoundaryInterval (FactorizationHomology.Surface.plane.{u} false),
      I.collar = FactorizationHomology.Surface.planeProd IncreasingMap.id negExp :=
  fun ⟨I, h⟩ => Surface.not_isProperAtEnd_planeProd_id_negExp (h ▸ I.isProperAtEnd)

/-- **Closed surfaces** have no boundary and no puncture, and so no marked interval. -/
theorem isEmpty_of_compactSpace [CompactSpace S] : IsEmpty (BoundaryInterval S) := by
  refine ⟨fun I => ?_⟩
  have := ((Surface.isProperAtEnd_iff_isClosedEmbedding _).1 I.isProperAtEnd 0).compactSpace
  obtain ⟨M, hM⟩ := (isCompact_range (f := fun p : {p : FactorizationHomology.Surface.plane.{u}
    false // 0 ≤ ModelDisk.toPlane p 0} => ModelDisk.toPlane p.1 0) (by
      exact (continuous_apply (0 : Fin 2)).comp ((PiLp.continuous_ofLp 2 _).comp
        (ModelDisk.continuous_toPlane.comp continuous_subtype_val)))).bddAbove
  have h := hM ⟨⟨Surface.planePoint (max M 0 + 1) 0,
    (le_max_right M 0).trans (lt_add_one _).le⟩, rfl⟩
  exact absurd ((le_max_left M 0).trans_lt (lt_add_one _)) (not_lt.2 h)

/-! ### Discs attached along the interval -/

/-- **The push off the interval.**  There are a disc embedded in the collar of the interval and an
isotopy of embeddings from the identity of the surface to an embedding that misses this disc. -/
theorem exists_pushOff (I : BoundaryInterval S) :
    ∃ (d : FactorizationHomology.Surface.plane false ⟶ S) (φ : S ⟶ S) (_ : Path (𝟙 S) φ),
      Set.range ((FactorizationHomology.Surface.forget false).map d) ⊆
        Set.range ((FactorizationHomology.Surface.forget false).map I.collar) ∧
      Disjoint (Set.range ((FactorizationHomology.Surface.forget false).map d))
        (Set.range ((FactorizationHomology.Surface.forget false).map φ)) := by
  refine ⟨Surface.planeProd beyond IncreasingMap.id ≫ I.collar,
    Surface.push I.collar I.isProperAtEnd squeeze fixesNonpos_squeeze,
    { toFun := fun t => Surface.push I.collar I.isProperAtEnd (mix t IncreasingMap.id squeeze)
        (fixesNonpos_id.mix fixesNonpos_squeeze t)
      continuous_toFun := Surface.continuous_push _ _ _ _ (continuous_mix _ _)
      source' := (Surface.push_congr _ _ (mix_zero _ _) _ _).trans (Surface.push_id _ _)
      target' := Surface.push_congr _ _ (mix_one _ _) _ _ }, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, (Surface.forget_map_comp_apply _ _ x).symm⟩
  · rw [Set.disjoint_right]
    rintro _ ⟨x, rfl⟩ ⟨y, h⟩
    exact Surface.forget_map_push_ne _ _ _ (fun x y => (squeeze_lt_beyond x y).ne) x y h.symm

/-- The collars through which factorization homology is a module category are collars of marked
intervals. -/
theorem exists_of_isIntervalModuleOf {k : Type w} [CommRing k]
    {S : FactorizationHomology.Surface.{w + 1} false}
    {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrTensor.PrOp.{w} k}
    {c : FactorizationHomology.Surface.plane.{w + 1} false ⟶ S} {A : Pr.{w, w, w + 1} k}
    [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
    {M : Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
    (h : IsIntervalModuleOf 𝔽 c A θ M) : ∃ I : BoundaryInterval S, I.collar = c :=
  ⟨⟨c, h.2.1.1⟩, rfl⟩

end

end Published2.BoundaryInterval.Sanity
