/-
Tests for the disjoint union of embeddings of planes.
-/
import Canon.Published2.DiscEmbeddings.Union
import Canon.FactorizationHomology.Coefficient

/-!
# Tests for the disjoint union of embeddings of planes

* The two embeddings are the restrictions to the first and to the last planes, and they go to
  different planes.
* The union is a functor of two variables: identities go to the identity and composites to
  composites. The empty embedding is a unit on both sides, and the union is associative.
* The product of the first two, and of the last two, of three planes are the unions of the product
  of two planes with the identity of a plane.
-/

noncomputable section

namespace Published2.DiscEmbeddings.UnionSanity

open FactorizationHomology FactorizationHomology.Disk2Op

variable {l m n l' m' n' m'' n'' : ℕ}

theorem union_index_castAdd (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n') (i : Fin m) :
    (union f g).index (i.castAdd m') = (f.index i).castAdd n' := by
  simp [union]

theorem union_index_natAdd (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n') (i : Fin m') :
    (union f g).index (i.natAdd m) = (g.index i).natAdd n := by
  simp [union]

/-- The first planes are embedded by the first map. -/
theorem union_map_castAdd (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n') (i : Fin m) :
    (union f g).map (i.castAdd m') = f.map i := by
  simp [union]

/-- The last planes are embedded by the second map. -/
theorem union_map_natAdd (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n') (i : Fin m') :
    (union f g).map (i.natAdd m) = g.map i := by
  simp [union]

/-- **The identities go to the identity.** -/
theorem union_refl : union (PlanesEmbedding.refl m) (PlanesEmbedding.refl n) =
    PlanesEmbedding.refl (m + n) :=
  PlanesEmbedding.ext'
    (funext (Fin.addCases (fun i => union_index_castAdd _ _ i) fun i => union_index_natAdd _ _ i))
    (funext (Fin.addCases (fun i => union_map_castAdd _ _ i) fun i => union_map_natAdd _ _ i))

/-- **The union of two composites** is the composite of the unions. -/
theorem union_comp (f : PlanesEmbedding l m) (f' : PlanesEmbedding m n) (g : PlanesEmbedding l' m')
    (g' : PlanesEmbedding m' n') :
    union (f.comp f') (g.comp g') = (union f g).comp (union f' g') := by
  refine PlanesEmbedding.ext' (funext (Fin.addCases (fun i => ?_) fun i => ?_))
    (funext (Fin.addCases (fun i => ?_) fun i => ?_))
  all_goals
    simp only [PlanesEmbedding.comp, Function.comp_apply, union_index_castAdd, union_index_natAdd,
      union_map_castAdd, union_map_natAdd]

/-- The empty embedding is a unit on the right. -/
theorem union_empty (f : PlanesEmbedding m n) : union f (PlanesEmbedding.refl 0) = f :=
  PlanesEmbedding.ext' (funext fun i => union_index_castAdd f (PlanesEmbedding.refl 0) i)
    (funext fun i => union_map_castAdd f (PlanesEmbedding.refl 0) i)

/-- The empty embedding is a unit on the left. -/
theorem empty_union_map (f : PlanesEmbedding m n) (i : Fin m) :
    (union (PlanesEmbedding.refl 0) f).map (i.natAdd 0) = f.map i ∧
      (union (PlanesEmbedding.refl 0) f).index (i.natAdd 0) = (f.index i).natAdd 0 :=
  ⟨union_map_natAdd _ f i, union_index_natAdd _ f i⟩

/-- **The union is associative**: the planes of three embeddings are numbered in the same way. -/
theorem union_assoc (f : PlanesEmbedding m n) (g : PlanesEmbedding m' n')
    (h : PlanesEmbedding m'' n'') (i : Fin (m + (m' + m''))) :
    (union (union f g) h).map (i.cast (add_assoc m m' m'').symm) = (union f (union g h)).map i ∧
      ((union (union f g) h).index (i.cast (add_assoc m m' m'').symm)).cast (add_assoc n n' n'') =
        (union f (union g h)).index i := by
  refine Fin.addCases (fun i => ?_) (Fin.addCases (fun i => ?_) fun i => ?_) i
  · have e : (i.castAdd (m' + m'')).cast (add_assoc m m' m'').symm =
        (i.castAdd m').castAdd m'' := rfl
    simp only [e, union_map_castAdd, union_index_castAdd, true_and]
    rfl
  · have e : ((i.castAdd m'').natAdd m).cast (add_assoc m m' m'').symm =
        (i.natAdd m).castAdd m'' := rfl
    simp only [e, union_map_castAdd, union_map_natAdd, union_index_castAdd, union_index_natAdd,
      true_and]
    rfl
  · have e : ((i.natAdd m').natAdd m).cast (add_assoc m m' m'').symm = i.natAdd (m + m') :=
      Fin.ext (by simp [add_assoc])
    simp only [e, union_map_natAdd, union_index_natAdd, true_and]
    exact Fin.ext (by simp [add_assoc])

/-- **The product of the first two of three planes** is the product of two planes beside the
identity. -/
theorem union_mulMap_refl : union mulMap (PlanesEmbedding.refl 1) = mulLeftMap := by
  refine PlanesEmbedding.ext' (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
  exacts [rfl, rfl, rfl, rfl, rfl, PlaneMap.prod_id.symm]

/-- **The product of the last two of three planes** is the identity beside the product of two
planes. -/
theorem union_refl_mulMap : union (PlanesEmbedding.refl 1) mulMap = mulRightMap := by
  refine PlanesEmbedding.ext' (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
  exacts [rfl, rfl, rfl, PlaneMap.prod_id.symm, rfl, rfl]

/-- The unit beside the identity sends a plane to the second of two planes. -/
theorem union_unitMap_refl : union unitMap (PlanesEmbedding.refl 1) = unitLeftMap := by
  refine PlanesEmbedding.ext' (funext fun i => ?_) (funext fun i => ?_) <;> fin_cases i
  exacts [rfl, PlaneMap.prod_id.symm]

end Published2.DiscEmbeddings.UnionSanity

end
