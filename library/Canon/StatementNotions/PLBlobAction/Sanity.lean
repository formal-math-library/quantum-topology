import Canon.Lemmas.StatementNotions.PLBlobAction.Bend
import Canon.Lemmas.StatementNotions.PLBlobChain.DegreeZero
import Canon.Lemmas.StatementNotions.PLFields.LabelledCells
import Canon.StatementNotions.PLBlobAction
import Canon.StatementNotions.PLFields.Sanity

/-!
# Tests for the action of homeomorphisms on blob complexes

* Homeomorphisms carry the field, the blobs and their labels along.  In degree `0` they act on
  fields.  They act by isomorphisms.
* All homeomorphisms of a manifold act on its blob complex without boundary condition, for instance
  the reflection of the interval, and all those of a closed manifold.  With one boundary value the
  homeomorphisms act that fix it; the reflection of the interval does not fix the boundary value
  that is `0` at one end and `1` at the other.
* Homeomorphisms of the interval move blobs, and different ones act differently.
* The gluing map is natural with respect to homeomorphisms.
-/

noncomputable section

namespace PLBlob.PLBlobActionSanity

open CategoryTheory Set Pointwise
open LocalRelations PLFieldsSanity SignedTuples SystemOfFields

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X Z : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) {C : Set (S.Field X.boundary)} {C' : Set (S.Field Z.boundary)}
  (f : MulAction.stabilizer (PLHomeo X.carrier X.carrier) C)

theorem splits_homeo (y : S.Field X) (hy : S.bd y ∈ C) :
    ∃ w, S.Splits (.homeo f.1) w y ∧ S.bd w ∈ C :=
  ⟨S.map f.1 y, S.restricts_map f.1 y, S.bd_map f.1 y ▸ f.2.subset (smul_mem_smul_set hy)⟩

section

variable {m : ℕ} {B B' : Fin m ↪ Blob X} {x : S.Field X}
  {v v' : ∀ b : Blob X, S.Field b.ball →₀ K}

/-- The chain map of a homeomorphism carries the field, the blobs and their labels along. -/
theorem homeoMap_chain (hx : U.IsDiagram C (entries B) x v) (hB : S.IsImage f.1 B v B' v') :
    (U.homeoMap C f).f m (U.chain C B x v) = U.chain C B' (S.map f.1 x) v' :=
  push_chain_of_isImage (h := .homeo f.1) (splits_homeo f) hx (S.restricts_map f.1 x) hB

/-- The chain map of a homeomorphism `f` takes a field `x` to `f x`. -/
theorem homeoMap_field (hx : S.bd x ∈ C) :
    (U.homeoMap C f).f 0 (U.chain C .ofIsEmpty x 0) = U.chain C .ofIsEmpty (S.map f.1 x) 0 :=
  homeoMap_chain U f (isDiagram_empty (by simp) hx) nofun

/-- **A homeomorphism carries the field, the blobs and their labels along**. -/
theorem homeoAction_chain (hx : U.IsDiagram C (entries B) x v) (hB : S.IsImage f.1 B v B' v') :
    HomologicalComplex.Hom.f (U.homeoAction C f) m (U.chain C B x v) =
      U.chain C B' (S.map f.1 x) v' :=
  homeoMap_chain U f hx hB

end

/-- Homeomorphisms act by isomorphisms. -/
theorem isIso_homeoAction : IsIso (End.asHom (U.homeoAction C f)) :=
  (isUnit_iff_isIso _).1 ((Group.isUnit f).map (U.homeoAction C))

/-! ### Which homeomorphisms act -/

theorem mem_stabilizer_univ (f : PLHomeo X.carrier X.carrier) :
    f ∈ MulAction.stabilizer _ (univ : Set (S.Field X.boundary)) := smul_set_univ

/-- **All homeomorphisms of `X` act** on the blob complex without boundary condition. -/
def fullAction : PLHomeo X.carrier X.carrier →*
    End (U.blobComplex (univ : Set (S.Field X.boundary))) :=
  (U.homeoAction univ).comp ((MonoidHom.id _).codRestrict _ mem_stabilizer_univ)

/-- All homeomorphisms carry the field, the blobs and their labels along. -/
theorem fullAction_chain (f : PLHomeo X.carrier X.carrier) {m : ℕ} {B B' : Fin m ↪ Blob X} {x v v'}
    (hx : U.IsDiagram univ (entries B) x v) (hB : S.IsImage f B v B' v') :
    HomologicalComplex.Hom.f (fullAction U f) m (U.chain univ B x v) =
      U.chain univ B' (S.map f x) v' :=
  homeoAction_chain U ⟨f, mem_stabilizer_univ f⟩ hx hB

/-- **All homeomorphisms of a closed manifold act** on its blob complex: the empty boundary has only
one boundary value. -/
theorem stabilizer_eq_top [IsEmpty X.boundary] (C : Set (S.Field X.boundary)) :
    MulAction.stabilizer (PLHomeo X.carrier X.carrier) C = ⊤ := by
  obtain ⟨_⟩ := (nonempty_unique_field_iff S X.boundary).2 n.le_succ
  exact eq_top_iff.2 fun f _ => (image_congr fun c _ => Subsingleton.elim _ c).trans (image_id C)

/-- With one boundary value `c` the homeomorphisms act that take `c` to itself. -/
theorem mem_stabilizer_singleton_iff {c : S.Field X.boundary} {f : PLHomeo X.carrier X.carrier} :
    f ∈ MulAction.stabilizer (PLHomeo X.carrier X.carrier) ({c} : Set (S.Field X.boundary)) ↔
      S.map (Manifold.Homeo.boundary f) c = c := by
  rw [MulAction.stabilizer_singleton]
  exact MulAction.mem_stabilizer_iff

/-- The function `t` on the interval. -/
def coordField : (maps 1 ℝ).Field interval := ⟨⟨interval.coord, interval.continuous_coord⟩, le_rfl⟩

theorem map_reflection_apply (p : interval) :
    ((maps 1 ℝ).map interval.reflection coordField).1 p = 1 - interval.coord p :=
  (congrFun ((maps 1 ℝ).restricts_map_symm interval.reflection coordField) p).trans
    (interval.coord_reflection p)

/-- **The reflection of the interval acts**, although it exchanges the ends: it takes the function
`t` to `1 - t`. -/
theorem exists_fullAction_reflection (U : LocalRelations (maps 1 ℝ) K) :
    ∃ y : (maps 1 ℝ).Field interval, (∀ p, y.1 p = 1 - interval.coord p) ∧
      HomologicalComplex.Hom.f (fullAction U interval.reflection) 0
        (U.chain univ .ofIsEmpty coordField 0) = U.chain univ .ofIsEmpty y 0 :=
  ⟨_, map_reflection_apply, fullAction_chain U _ (isDiagram_empty (by simp) trivial) nofun⟩

/-- **Non-example**: the reflection of the interval does not preserve the boundary value that is `0`
at one end and `1` at the other. -/
theorem map_reflection_bd_ne :
    (maps 1 ℝ).map (Manifold.Homeo.boundary interval.reflection) ((maps 1 ℝ).bd coordField) ≠
      (maps 1 ℝ).bd coordField := fun h => by
  obtain ⟨p, hp⟩ := (interval.mem_range_incl_iff (interval.mk 0 (by simp))).2 (.inl rfl)
  rw [← (maps 1 ℝ).bd_map] at h
  have h2 : 1 - interval.coord (interval.incl p) = interval.coord (interval.incl p) :=
    (map_reflection_apply _).symm.trans <| (congrFun ((maps 1 ℝ).restricts_bd _) p).symm.trans <|
      congr(($h).1 p).trans (congrFun ((maps 1 ℝ).restricts_bd coordField) p)
  rw [hp, interval.coord_mk] at h2
  norm_num at h2

/-! ### Different homeomorphisms act differently -/

/-- The action moves blobs, even when there is only one field. -/
theorem fullAction_bend_ne_one :
    fullAction (LocalRelations.all (functions 1 Unit) ℚ) interval.bend ≠ 1 := fun h => by
  obtain ⟨B, B', x, v, hx, hB, hne⟩ := interval.exists_isImage_bend
  have h' := fullAction_chain _ interval.bend hx hB
  rw [h] at h'
  exact hne h'

/-- Different homeomorphisms of the interval act differently on the blob complex of maps to the
line. -/
theorem homeoAction_injective [Nontrivial K] (U : LocalRelations (maps 1 ℝ) K) :
    Function.Injective (U.homeoAction (X := interval) univ) := by
  refine (injective_iff_map_eq_one _).2 fun f h => ?_
  let x : {x : (maps 1 ℝ).Field interval // (maps 1 ℝ).bd x ∈ univ} := ⟨coordField, trivial⟩
  let y : {x : (maps 1 ℝ).Field interval // (maps 1 ℝ).bd x ∈ univ} :=
    ⟨(maps 1 ℝ).map f.1 x.1, trivial⟩
  obtain ⟨e, he⟩ := exists_zero_equiv U univ
  have h1 := homeoMap_field U f x.2
  rw [show U.homeoMap univ f = 𝟙 _ from h] at h1
  have h2 : x = y := Finsupp.single_left_injective one_ne_zero
    ((he .ofIsEmpty x 0).symm.trans ((congrArg e h1).trans (he .ofIsEmpty y 0)))
  refine Subtype.ext (PLHomeo.ext fun p => interval.ext ?_)
  exact congr(($h2).1.1 (f.1 p)).trans (congrFun ((maps 1 ℝ).restricts_map f.1 x.1) p).symm

/-! ### Gluing -/

/-- **The gluing map is natural** with respect to homeomorphisms. -/
theorem homeoAction_comp_glue {g : Gluing X Z} (h : ∀ c ∈ C, ∃ c' ∈ C', S.GluesTo g c c')
    {f' : MulAction.stabilizer (PLHomeo Z.carrier Z.carrier) C'}
    (hf : ∀ x, f'.1 (g.proj x) = g.proj (f.1 x)) :
    End.asHom (U.homeoAction C f) ≫ U.glue g h =
      U.glue g h ≫ End.asHom (U.homeoAction C' f') :=
  push_comp_push_eq (h := .homeo f.1) (h' := .glue g (.homeo (.refl _)))
    (k := .glue g (.homeo (.refl _))) (k' := .homeo f'.1) (funext fun x => (hf x).symm)
    (splits_homeo f) _ _ (splits_homeo f')

end PLBlob.PLBlobActionSanity

end
