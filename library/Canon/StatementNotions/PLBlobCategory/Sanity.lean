import Canon.Lemmas.FurtherNotions.BlobComplex.Evaluation
import Canon.Lemmas.FurtherProofs.BlobGluing.BlobCategory
import Canon.Lemmas.FurtherProofs.BlobGluing.CutConditions
import Canon.Lemmas.StatementNotions.AInfinityCategory.Category
import Canon.Lemmas.StatementNotions.AInfinityCategory.Contractible
import Canon.Lemmas.StatementNotions.ChainPairing.Homologous
import Canon.Lemmas.StatementNotions.OneBall.Maps
import Canon.Lemmas.StatementNotions.PLBlobCategory.Agreement
import Canon.Lemmas.StatementNotions.PLBlobCategory.BallCategory
import Canon.Lemmas.StatementNotions.PLBlobComplex.Contractible
import Canon.Lemmas.StatementNotions.PLCollar.Examples
import Canon.Lemmas.StatementNotions.PLTopology.Decompositions
import Canon.Models.StatementNotions.PLBlobCategory.Maps
import Canon.StatementNotions.PLBlobCategory
import Canon.StatementNotions.PLUnion.Sanity

/-!
# Tests for the A∞ category of blob complexes and its modules

* In degree zero, the morphisms from `x` to `y` are the combinations of fields on the cylinder that
  restrict to `x` and `y` at the ends and to a product field on the side; likewise for a manifold
  with a collar at the right or at the left.  If `Y` has no boundary, then every field on the
  cylinder is a morphism.
* If `Y` is the whole boundary of `M`, then the modules consist of the blob complexes of `M` with a
  collar, with a given field on the boundary.
* Fields are composed by gluing, and so they act; product morphisms are product fields.  The
  composition, the product morphisms and the actions are determined by this.  Families of
  homeomorphisms and collar maps act in one way only, up to homotopy.
* A homeomorphism of the interval acts as its product with `Y`.  So does a family of homeomorphisms,
  for one evaluation map exactly, and for all of them up to homotopy.
* There is a category of blob complexes exactly if there are evaluation maps and every single
  embedding of the interval acts by a map homotopic to the identity.  Then gluing, the product
  fields and any evaluation maps form one, and all others agree with it up to homotopy.
* If `Y` is a ball, then the morphisms are a resolution of the fields modulo local relations.
* Over a field the cylinders on a ball have such a category, for every system of fields and all
  local relations.
* If fields are maps to a space modulo homotopy, and `Y` is a ball, then two maps are homotopic as
  morphisms if and only if they are homotopic as maps relative to the boundary; for a point `Y`,
  this is the fundamental groupoid.  The cylinders on a ball, with collars, are modules over it.
* There are A∞ categories and modules with the same complexes whose composition and whose action are
  not gluing.
-/

noncomputable section

namespace PLBlob.PLBlobCategorySanity

open CategoryTheory MonoidalCategory Set OneBall LocalRelations SystemOfFields
open PLFieldsSanity PLLocalRelationsSanity Simplicial StatementNotions.SimplicialMonoid
open FurtherNotions.BlobComplex (IsEvaluationMap cylinderHomeoChains cylinderHomeos)

universe w

variable {n : ℕ} {S : SystemOfFields (n + 1)} {Y : Manifold n} {M : Manifold (n + 1)}

/-! ### Chains of degree zero -/

section Fields

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {d : S.Field Y.bdry}

/-- The **morphisms** from `x` to `y` on the interval `J`. -/
abbrev hom (_ : U.BlobCategory d) (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
    (J : OneBall) : ChainComplex (ModuleCat.{w} K) ℕ :=
  (U.cylinderComplex d x y).obj J

variable (A : U.BlobCategory d) (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d})
  {J : OneBall}

/-- A field on the cylinder `Y × J`, as a morphism of degree zero. -/
def morphism (u : S.Field (Y.cylinder J)) : 𝟙_ _ ⟶ hom A x y J := U.ofField _ u

/-- A field is a morphism from `x` to `y` if it restricts to `x` and `y` at the ends, and to the
product of `d` on the side. -/
theorem morphism_ne_zero_iff [Nontrivial K] {u : S.Field (Y.cylinder J)} :
    morphism A x y u ≠ 0 ↔ S.Restricts (Y.cylinderStart J) u x.1 ∧
      S.Restricts (Y.cylinderEnd J) u y.1 ∧ ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧
        S.Restricts (Y.cylinderSide J) u z :=
  (ofField_eq_zero_iff.not.trans not_not).trans bd_mem_cylinder_iff

variable (J)

/-- Morphisms of degree zero are combinations of fields with given ends. -/
theorem nonempty_zero_equiv_hom : Nonempty ((hom A x y J).X 0 ≃ₗ[K]
    ({u : S.Field (Y.cylinder J) // S.Restricts (Y.cylinderStart J) u x.1 ∧
      S.Restricts (Y.cylinderEnd J) u y.1 ∧ ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧
        S.Restricts (Y.cylinderSide J) u z} →₀ K)) := by
  obtain ⟨e, -⟩ := U.exists_zero_equiv (S.boundaryConditions J (Y.cylinderStart J)
    (Y.cylinderEnd J) (Y.cylinderSide J) x.1 y.1 d)
  exact ⟨e.trans (Finsupp.domLCongr (Equiv.subtypeEquivRight fun _ => bd_mem_cylinder_iff))⟩

variable (U) (p : BoundaryPart M Y) (r : S.Field p.rest)

/-- The right module in degree zero: the field at the end of the collar is given. -/
theorem nonempty_zero_equiv_right :
    Nonempty (((BlobCategory.rightComplex U d p r x).obj J).X 0 ≃ₗ[K]
      ({u : S.Field (p.collar J J.1.fst (.inl rfl)) // S.Restricts (p.collarRest J (.inl rfl)) u r ∧
        S.Restricts (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J) u x.1 ∧
          ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧
            S.Restricts (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) u z} →₀ K)) := by
  obtain ⟨e, -⟩ := U.exists_zero_equiv (S.boundaryConditions J (p.collarRest J (.inl rfl))
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderEnd J)
    (p.collarCylinder J (.inl rfl) ∘ Y.cylinderSide J) r x.1 d)
  exact ⟨e.trans (Finsupp.domLCongr (Equiv.subtypeEquivRight fun _ => bd_mem_collar_right_iff p))⟩

/-- The left module in degree zero: the field at the start of the collar is given. -/
theorem nonempty_zero_equiv_left :
    Nonempty (((BlobCategory.leftComplex U d p r x).obj J).X 0 ≃ₗ[K]
      ({u : S.Field (p.collar J J.1.snd (.inr rfl)) // S.Restricts (p.collarRest J (.inr rfl)) u r ∧
        S.Restricts (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J) u x.1 ∧
          ∃ z, S.Restricts (Y.bdry.cylinderProj J) d z ∧
            S.Restricts (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) u z} →₀ K)) := by
  obtain ⟨e, -⟩ := U.exists_zero_equiv (S.boundaryConditions J (p.collarRest J (.inr rfl))
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderStart J)
    (p.collarCylinder J (.inr rfl) ∘ Y.cylinderSide J) r x.1 d)
  exact ⟨e.trans (Finsupp.domLCongr (Equiv.subtypeEquivRight fun _ => bd_mem_collar_left_iff p))⟩

variable {U J}

/-- A field on `M` with a collar at the right, as an element of degree zero of the right module. -/
def rightChain (u : S.Field (p.collar J J.1.fst (.inl rfl))) :
    𝟙_ _ ⟶ (BlobCategory.rightComplex U d p r x).obj J := U.ofField _ u

/-- A field on `M` with a collar at the left, as an element of degree zero of the left module. -/
def leftChain (u : S.Field (p.collar J J.1.snd (.inr rfl))) :
    𝟙_ _ ⟶ (BlobCategory.leftComplex U d p r x).obj J := U.ofField _ u

/-- If `Y` has no boundary, then every field on `Y` is an object, and every field on the cylinder is
a morphism. -/
theorem exists_morphism_ne_zero [Nontrivial K] [hY : IsEmpty Y.bdry] :
    (∀ x, S.Restricts Y.bdryIncl x d) ∧
      ∀ e : S.Field (Y.cylinder J), ∃ x y, morphism A x y e ≠ 0 := by
  have hd (x : S.Field Y) : S.Restricts Y.bdryIncl x d := by
    obtain ⟨d', h⟩ := PLUnionSanity.exists_restricts_of_isEmpty Y.bdryIncl x
    exact eq_of_isEmpty d' d ▸ h
  refine ⟨hd, fun e => ?_⟩
  have h := isBoundaryCover_cylinder Y J
  obtain ⟨β, hβ, hβ'⟩ := exists_incl_comp_eq h.isPL_left fun x => (h.mem_iff _).2 (.inl ⟨x, rfl⟩)
  obtain ⟨τ, hτ, hτ'⟩ := exists_incl_comp_eq h.isPL_right fun x =>
    (h.mem_iff _).2 (.inr (.inl ⟨x, rfl⟩))
  have hs : Manifold.IsSum β τ := by
    refine ⟨hβ, hτ, (hβ' ▸ h.injective_left).of_comp, (hτ' ▸ h.injective_right).of_comp,
      disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun w => ?_)⟩
    · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact h.left_ne_right x y ((congrFun hβ' x).symm.trans
        ((congrArg _ hy.symm).trans (congrFun hτ' y)))
    · refine ((h.mem_iff _).1 ⟨w, rfl⟩).imp (fun ⟨x, hx⟩ => ⟨x, Manifold.incl_injective _
        ((congrFun hβ' x).trans hx)⟩) fun h' => ?_
      obtain ⟨x, hx⟩ | ⟨q, -⟩ := h'
      · exact ⟨x, Manifold.incl_injective _ ((congrFun hτ' x).trans hx)⟩
      · exact (hY.false (Y.bdry.cylinderProj J q)).elim
  obtain ⟨x, hx⟩ := S.exists_restricts_summand hs (S.bd e)
  obtain ⟨y, hy⟩ := S.exists_restricts_summand (PLTopology.IsSum.symm hs) (S.bd e)
  obtain ⟨c, ⟨⟨β', h', hcx⟩, ⟨τ', h'', hcy⟩, hc⟩, -⟩ :=
    existsUnique_cylinder (J := J) (hd x) (hd y) (by omega)
  obtain rfl : β' = β := (Manifold.incl_injective _).comp_left (h'.trans hβ'.symm)
  obtain rfl : τ' = τ := (Manifold.incl_injective _).comp_left (h''.trans hτ'.symm)
  obtain rfl : S.bd e = c :=
    eq_of_restricts₂ (fun w => eq_univ_iff_forall.1 hs.isCompl_range.sup_eq_top w) hx hy hcx hcy
  exact ⟨⟨x, hd x⟩, ⟨y, hd y⟩, ofField_eq_zero_iff.not.2 (not_not.2 ⟨⟨_, h', hcx⟩, ⟨_, h'', hcy⟩,
    hc⟩)⟩

end Fields

/-! ### The whole boundary -/

section Whole

theorem exists_eq_singleton {X : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {x : S.Field Y}
    {τ : Y → X} (hτ : IsPL τ) (hi : Function.Injective τ) (h : range X.incl ⊆ range τ)
    (hC : ∃! c, c ∈ C) (hx : ∀ c ∈ C, S.RestrictsBd τ c x) :
    ∃ e : Y.Homeo X.boundary, (∀ y, X.incl (e y) = τ y) ∧ C = {S.map e x} := by
  obtain ⟨c, hc, hC⟩ := hC
  obtain ⟨g, rfl, hg⟩ := hx c hc
  obtain ⟨g', hg', hgg⟩ := exists_incl_comp_eq hτ fun y => ⟨g y, rfl⟩
  obtain rfl := X.incl_injective.comp_left hgg
  obtain ⟨e, rfl⟩ := PLTopology.exists_homeo_of_bijective hg' ⟨hi.of_comp, fun w => by
    obtain ⟨y, hy⟩ := h ⟨w, rfl⟩
    exact ⟨y, X.incl_injective hy⟩⟩
  obtain rfl := S.restricts_homeo_iff.1 hg
  exact ⟨e, fun _ => rfl, eq_singleton_iff_unique_mem.2 ⟨hc, hC⟩⟩

theorem isEmpty_bdry_boundary (M : Manifold (n + 1)) : IsEmpty M.boundary.bdry := by
  cases n with
  | zero => exact ⟨fun y => y.2.elim fun _ h => h.1⟩
  | succ n =>
    have := PLManifoldSanity.isEmpty_boundary_boundary M
    exact ⟨fun y => isEmptyElim (⟨y.1, M.boundary.mem_bdry_carrier.1 y.2⟩ : M.boundary.boundary)⟩

variable {K : Type w} [CommRing K] (U : LocalRelations S K) (J : OneBall)
  {d : S.Field M.boundary.bdry} (r : S.Field (BoundaryPart.whole M).rest)
  (x : {x : S.Field M.boundary // S.Restricts M.boundary.bdryIncl x d})

/-- If `Y` is the **whole boundary** of `M`, then the values of the right module are the blob
complexes of `M` with the collar `∂M × J`, with the field `x` on the boundary. -/
theorem exists_right_eq_blobComplex :
    ∃ e : M.boundary.Homeo ((BoundaryPart.whole M).collar J J.1.fst (.inl rfl)).boundary,
      (∀ y, Manifold.incl _ (e y) = (BoundaryPart.whole M).collarCylinder J (.inl rfl)
        (M.boundary.cylinderEnd J y)) ∧
      (BlobCategory.rightComplex U d (.whole M) r x).obj J = U.blobComplex {S.map e x.1} := by
  let p := BoundaryPart.whole M
  have := isEmpty_bdry_boundary M
  obtain ⟨d', hd⟩ := PLUnionSanity.exists_restricts_of_isEmpty
    (isEmptyElim : M.boundary.bdry → p.rest) r
  refine (exists_eq_singleton ((p.isPL_collarCylinder J _).comp (M.boundary.isPL_cylinderEnd J))
    ((p.collarCylinder_injective J _).comp (M.boundary.cylinderEnd_injective J)) (fun q hq => ?_)
      (existsUnique_collar_right p isEmptyElim (eq_of_isEmpty d' d ▸ hd) x.2 (by omega))
        fun c hc => hc.2.1).imp fun e he => ⟨he.1, congrArg U.blobComplex he.2⟩
  obtain ⟨y, -⟩ | h | ⟨y, -⟩ := p.mem_range_collar_right_incl.1 hq
  · exact isEmptyElim y
  · exact h
  · exact isEmptyElim (M.boundary.bdry.cylinderProj J y)

/-- The same for the left module, whose collar starts with `x`. -/
theorem exists_left_eq_blobComplex :
    ∃ e : M.boundary.Homeo ((BoundaryPart.whole M).collar J J.1.snd (.inr rfl)).boundary,
      (∀ y, Manifold.incl _ (e y) = (BoundaryPart.whole M).collarCylinder J (.inr rfl)
        (M.boundary.cylinderStart J y)) ∧
      (BlobCategory.leftComplex U d (.whole M) r x).obj J = U.blobComplex {S.map e x.1} := by
  let p := BoundaryPart.whole M
  have := isEmpty_bdry_boundary M
  obtain ⟨d', hd⟩ := PLUnionSanity.exists_restricts_of_isEmpty
    (isEmptyElim : M.boundary.bdry → p.rest) r
  refine (exists_eq_singleton ((p.isPL_collarCylinder J _).comp (M.boundary.isPL_cylinderStart J))
    ((p.collarCylinder_injective J _).comp (M.boundary.cylinderStart_injective J)) (fun q hq => ?_)
      (existsUnique_collar_left p isEmptyElim (eq_of_isEmpty d' d ▸ hd) x.2 (by omega))
        fun c hc => hc.2.1).imp fun e he => ⟨he.1, congrArg U.blobComplex he.2⟩
  obtain ⟨y, -⟩ | h | ⟨y, -⟩ := p.mem_range_collar_left_incl.1 hq
  · exact isEmptyElim y
  · exact h
  · exact isEmptyElim (M.boundary.bdry.cylinderProj J y)

end Whole

/-! ### Gluing -/

section Gluing

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {d : S.Field Y.bdry}
  {x y z : {x : S.Field Y // S.Restricts Y.bdryIncl x d}} {J J' : OneBall}
  {a b c : ℝ} {hab : a < b} {hbc : b < c}

section Map

variable {X X' W : Manifold (n + 1)} {C : Set (S.Field X.boundary)} {C' : Set (S.Field X'.boundary)}
  {D : Set (S.Field W.boundary)} {i : X → W} {i' : X' → W}
  {m m' : U.blobComplex C ⊗ U.blobComplex C' ⟶ U.blobComplex D} (hm : U.IsGluingMap i i' m)
include hm

/-- There is at most one gluing map. -/
theorem isGluingMap_unique (hm' : U.IsGluingMap i i' m') : m = m' := hm.unique hm'

/-- The zero map is not a gluing map, if there are fields. -/
theorem ne_zero_of_isGluingMap [Nontrivial K] {u : S.Field X} {v : S.Field X'} (hu : S.bd u ∈ C)
    (hv : S.bd v ∈ C') : m ≠ 0 := by
  rintro rfl
  obtain ⟨w, hw, -, -, h⟩ := hm.exists_right hu hv
  exact ofField_eq_zero_iff.not.2 (not_not.2 hw) (h.symm.trans (by simp))

end Map

variable (A B : U.BlobCategory d)

/-- Homeomorphisms of intervals act on fields. -/
theorem morphism_comp_map [Nontrivial K] {e : S.Field (Y.cylinder J)} (he : morphism A x y e ≠ 0)
    (f : J ⟶ J') : morphism A x y e ≫ (U.cylinderComplex d x y).map f =
      morphism A x y (S.map (Y.cylinderHomeo f) e) :=
  ofField_push (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f)
    (not_not.1 (ofField_eq_zero_iff.not.1 he)) (S.restricts_map _ e)

theorem morphism_map_ne_zero [Nontrivial K] {e : S.Field (Y.cylinder J)}
    (he : morphism A x y e ≠ 0) (f : J ⟶ J') :
    morphism A x y (S.map (Y.cylinderHomeo f) e) ≠ 0 :=
  ofField_eq_zero_iff.not.2 (not_not.2 (S.bd_map (Y.cylinderHomeo f) e ▸
    Y.map_mem_boundaryConditions f (not_not.1 (ofField_eq_zero_iff.not.1 he))))

/-- Fields on adjacent cylinders are composed by **gluing**. -/
theorem comp_morphism [Nontrivial K] {u : S.Field (Y.cylinder (.mk hab))}
    {v : S.Field (Y.cylinder (.mk hbc))} {w : S.Field (Y.cylinder (.mk (hab.trans hbc)))}
    (hu : morphism A x y u ≠ 0) (hv : morphism A y z v ≠ 0)
    (hwu : S.Restricts (Y.cylinderIncl (subset_left hab hbc)) w u)
    (hwv : S.Restricts (Y.cylinderIncl (subset_right hab hbc)) w v) :
    (λ_ _).inv ≫ (morphism A x y u ⊗ₘ morphism A y z v) ≫ A.comp x y z hab hbc =
      morphism A x z w :=
  (A.isGluingMap_comp x y z hab hbc).ofField (not_not.1 (ofField_eq_zero_iff.not.1 hu))
    (not_not.1 (ofField_eq_zero_iff.not.1 hv)) hwu hwv

/-- Product morphisms are product fields. -/
theorem product_eq {e : S.Field (Y.cylinder J)} (he : S.Restricts (Y.cylinderProj J) x.1 e) :
    A.product x J = U.ofField _ e := by
  obtain ⟨e', he', h⟩ := A.exists_product_eq x J
  exact S.restricts_unique he' he ▸ h

/-- The composition and the product morphisms are unique, and so is the action of the families of
homeomorphisms and collar maps, up to homotopy. -/
theorem comp_eq_comp : A.comp = B.comp ∧ A.product = B.product ∧
    ∀ x y, Nonempty (Homotopy (A.families x y) (B.families x y)) := A.unique B

/-- The composition depends on no choice: from whatever disjoint union `Z` of the two cylinders, and
by whatever gluing, the long cylinder is obtained, to unite the diagrams on `Z` and to glue them is
the composition. -/
theorem comp_eq_of_isSumMap_of_isPushMap {Z : Manifold (n + 1)} {u : Y.cylinder (.mk hab) → Z}
    {u' : Y.cylinder (.mk hbc) → Z} {g : Gluing Z (Y.cylinder (.mk (hab.trans hbc)))}
    (hg : g.proj ∘ u = Y.cylinderIncl (subset_left hab hbc))
    (hg' : g.proj ∘ u' = Y.cylinderIncl (subset_right hab hbc)) {E : Set (S.Field Z.boundary)}
    {s : hom A x y (.mk hab) ⊗ hom A y z (.mk hbc) ⟶ U.blobComplex E}
    {f : U.blobComplex E ⟶ hom A x z (.mk (hab.trans hbc))} (hs : IsSumMap u u' s)
    (hf : IsPushMap (.glue g (.homeo (.refl _))) f) : A.comp x y z hab hbc = s ≫ f :=
  (A.isGluingMap_comp x y z hab hbc).unique ⟨Z, u, u', g, E, s, f, hg, hg', hs, hf, rfl⟩

/-- A single homeomorphism `f` of the interval acts on the diagrams on the cylinder as **`Y × f`**
does. -/
theorem vertexChain_families (f : OneBall.unit ⟶ OneBall.unit) {φ : (embeddings ∅) _⦋0⦌}
    (hφ : φ.1 = fun _ q => f.1 q) :
    vertexChain K φ ▷ _ ≫ A.families x y = (λ_ (hom A x y .unit)).hom ≫
      U.push (.homeo (Y.cylinderHomeo f))
        (exists_splits_homeo _ fun _ => Y.map_mem_boundaryConditions f) :=
  (A.families_vertex x y φ le_rfl zero_lt_one le_rfl f fun p q => congrArg Subtype.val
    (congrFun₂ hφ p q)).trans (by simp; rfl)

/-- The family `j` of homeomorphisms of the cylinder `Y × [0, 1]` is the **product** of `Y` and the
family `i` of homeomorphisms of the interval. -/
def IsProductFamily {L : SSet.{w}} (i : L ⟶ simplices.obj (embeddings ∅))
    (j : L ⟶ SSet.uliftFunctor.obj (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1)) :
    Prop :=
  ∀ n σ t q, let q' := homeoSimplices.eval (j.app n σ).down t q
    Y.cylinderProj _ q' = Y.cylinderProj _ q ∧
      Y.cylinderHeight _ q' = (i.app n σ).down.1 t (Y.cylinderHeight _ q)

theorem rim_eq_empty [IsEmpty Y.bdry] : Y.rim = ∅ :=
  eq_empty_of_forall_notMem fun y hy => IsEmpty.false (⟨y.1, y, hy, rfl⟩ : Y.bdry)

/-- If `Y` has no boundary, then a **family** of homeomorphisms of the interval acts, up to
homotopy, as its product with `Y` does by any map `e` that extends the action of single
homeomorphisms. -/
theorem nonempty_homotopy_families [IsEmpty Y.bdry]
    {e : homeoChains K (Y.cylinder .unit) (Y.cylinder .unit) 1 ⊗ hom A x y .unit ⟶
      hom A x y .unit}
    (he : FurtherNotions.BlobComplex.ExtendsHomeoAction (X := Y.cylinder .unit) U e) {L : SSet.{w}}
    {i : L ⟶ simplices.obj (embeddings ∅)}
    {j : L ⟶ SSet.uliftFunctor.obj (homeoSimplices (Y.cylinder .unit) (Y.cylinder .unit) 1)}
    (hij : IsProductFamily i j) :
    Nonempty (Homotopy (SSet.chainComplexMap i (ModuleCat.of K K) ▷ _ ≫ A.families x y)
      (SSet.chainComplexMap j (ModuleCat.of K K) ▷ _ ≫ e)) := by
  have h := (A.actsThrough_families x y).2 e he
  rw [rim_eq_empty, nhdsSet_empty, Filter.smallSets_bot, Filter.eventually_pure] at h
  exact h L i j fun n σ t => ⟨fun q hq => (hq ⟨q, rfl⟩).elim, fun q => ⟨_, rfl, (hij n σ t q).1,
    fun _ => congrArg Subtype.val (hij n σ t q).2⟩⟩

/-- **Evaluation**: every family `σ` of homeomorphisms of the interval has a product `τ` with `Y`,
and it acts on each combination of diagrams as an evaluation map lets `τ` act.  If `Y` has a
boundary, then `τ` moves the side of the cylinder. -/
theorem exists_pairing_families_eq :
    ∃ e : cylinderHomeoChains K Y ⊗ hom A x y .unit ⟶ hom A x y .unit,
      IsEvaluationMap (Y := Y) U e ∧
      ∀ {m : ℕ} (σ : (embeddings ∅) _⦋m⦌), (∀ t, Function.Surjective (σ.1 t)) →
        ∃ τ : (cylinderHomeos Y : SSet) _⦋m⦌,
          (∀ t q, Y.cylinderProj _ (cylinderHomeos.eval τ t q) = Y.cylinderProj _ q ∧
            Y.cylinderHeight _ (cylinderHomeos.eval τ t q) = σ.1 t (Y.cylinderHeight _ q)) ∧
          ∀ {q : ℕ} (b : (hom A x y .unit).X q),
            FieldTheoryResults.BlobAction.pairing (A.families x y) rfl
              (StatementNotions.ChainPairing.simplexChain K ⟨σ⟩) b =
                FieldTheoryResults.BlobAction.pairing e rfl
                  (StatementNotions.ChainPairing.simplexChain K ⟨τ⟩) b := by
  obtain ⟨e, he, h⟩ := A.actsByEvaluation_families x y
  refine ⟨e, he, fun σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := FurtherNotions.BlobComplex.exists_isProductFamily hσ
  exact ⟨τ, fun t => (hτ t).2, h σ τ hτ⟩

variable (U d) in
/-- **When the category exists**: exactly if the chains on the homeomorphisms of `Y × [0, 1]` act by
evaluation maps, and every embedding of the unit interval into itself, followed by gluing product
fields to both ends, acts by a map homotopic to the identity. -/
theorem nonempty_blobCategory_iff :
    Nonempty (U.BlobCategory d) ↔ U.HasEvaluationMaps d ∧ U.EmbeddingsActTrivially d :=
  U.nonempty_blobCategory_iff d

/-- **The construction**: let the chains on the homeomorphisms of `Y × [0, 1]` that are products on
the boundary act by evaluation maps `e`, and let every single embedding of the interval act by a map
homotopic to the identity.  Then there is a category of blob complexes in which diagrams on adjacent
cylinders are united and glued, the product morphisms are the product fields, and each family `σ` of
homeomorphisms of the interval acts as `e` lets its product `τ` with `Y` act.  All others agree with
it, up to homotopies of the actions of families. -/
theorem exists_eq_of_evaluation (h : U.EmbeddingsActTrivially d)
    {e : ∀ x y, cylinderHomeoChains K Y ⊗ (U.cylinderComplex d x y).obj .unit ⟶
      (U.cylinderComplex d x y).obj .unit} (he : ∀ x y, IsEvaluationMap (Y := Y) U (e x y)) :
    ∃ B : U.BlobCategory d,
      (∀ x y z {a b c : ℝ} (hab : a < b) (hbc : b < c), ∃ (Z : Manifold (n + 1))
        (i : Y.cylinder (.mk hab) → Z) (j : Y.cylinder (.mk hbc) → Z) (h : Manifold.IsSum i j)
        (g : GluingSequence Z (Y.cylinder (.mk (hab.trans hbc)))) (E : Set (S.Field Z.boundary))
        (hE : _) (hD : _), (g.proj ∘ i = Y.cylinderIncl (subset_left hab hbc) ∧
          g.proj ∘ j = Y.cylinderIncl (subset_right hab hbc)) ∧
            B.comp x y z hab hbc = U.sum (C'' := E) h hE ≫ U.push g hD) ∧
      (∀ x J, ∃ u, S.Restricts (Y.cylinderProj J) x.1 u ∧ B.product x J = U.ofField _ u) ∧
      (∀ x y {m q : ℕ} σ τ, FurtherNotions.BlobComplex.IsProductFamily (m := m) σ τ →
        ∀ b : (hom B x y .unit).X q, FieldTheoryResults.BlobAction.pairing (B.families x y) rfl
          (StatementNotions.ChainPairing.simplexChain K ⟨σ⟩) b = FieldTheoryResults.BlobAction.pairing (e x y)
            rfl (StatementNotions.ChainPairing.simplexChain K ⟨τ⟩) b) ∧
      ∀ B' : U.BlobCategory d, B'.comp = B.comp ∧ B'.product = B.product ∧
        ∀ x y, Nonempty (Homotopy (B'.families x y) (B.families x y)) :=
  let ⟨A⟩ := HasEvaluationMaps.nonempty_blobCategory (fun x y => ⟨_, (he x y).extendsHomeoAction⟩) h
  A.exists_eq_of_evaluation he

variable {A} {p : BoundaryPart M Y} {r : S.Field p.rest}

/-- A homeomorphism of the interval acts on the diagrams on `M` with a collar at the right by moving
the collar. -/
theorem right_vertexChain_families (R : A.RightModule p r) (f : OneBall.unit ⟶ OneBall.unit)
    {φ : (embeddings {0}) _⦋0⦌} (hφ : φ.1 = fun _ q => f.1 q) :
    vertexChain K φ ▷ _ ≫ R.families x =
      (λ_ ((BlobCategory.rightComplex U d p r x).obj .unit)).hom ≫
        U.push (.homeo (p.rightHomeo f)) (exists_splits_homeo _ fun _ => p.map_rightHomeo_mem f) :=
  (R.families_vertex x φ zero_lt_one le_rfl f fun p q => congrArg Subtype.val
    (congrFun₂ hφ p q)).trans (by simp; rfl)

/-- The same for a collar at the left. -/
theorem left_vertexChain_families (L : A.LeftModule p r) (f : OneBall.unit ⟶ OneBall.unit)
    {φ : (embeddings {1}) _⦋0⦌} (hφ : φ.1 = fun _ q => f.1 q) :
    vertexChain K φ ▷ _ ≫ L.families x =
      (λ_ ((BlobCategory.leftComplex U d p r x).obj .unit)).hom ≫
        U.push (.homeo (p.leftHomeo f)) (exists_splits_homeo _ fun _ => p.map_leftHomeo_mem f) :=
  (L.families_vertex x φ le_rfl zero_lt_one f fun p q => congrArg Subtype.val
    (congrFun₂ hφ p q)).trans (by simp; rfl)

/-- A cylinder is glued to the collar at the right. -/
theorem right_act_morphism [Nontrivial K] (R : A.RightModule p r)
    {u : S.Field (p.collar (.mk hab) _ (.inl rfl))} {v : S.Field (Y.cylinder (.mk hbc))}
    {w : S.Field (p.collar (.mk (hab.trans hbc)) _ (.inl rfl))}
    (hu : rightChain (U := U) x p r u ≠ 0) (hv : morphism A x y v ≠ 0)
    (hwu : S.Restricts (p.collarIncl (hm' := .inl rfl) (subset_left hab hbc)) w u)
    (hwv : S.Restricts (p.collarCylinder _ (.inl rfl) ∘ Y.cylinderIncl (subset_right hab hbc)) w
      v) : (λ_ _).inv ≫ (rightChain x p r u ⊗ₘ morphism A x y v) ≫ R.act x y hab hbc =
        rightChain y p r w :=
  (R.isGluingMap_act x y hab hbc).ofField (not_not.1 (ofField_eq_zero_iff.not.1 hu))
    (not_not.1 (ofField_eq_zero_iff.not.1 hv)) hwu hwv

/-- A cylinder is glued to the collar at the left. -/
theorem left_act_morphism [Nontrivial K] (L : A.LeftModule p r)
    {u : S.Field (Y.cylinder (.mk hab))} {v : S.Field (p.collar (.mk hbc) _ (.inr rfl))}
    {w : S.Field (p.collar (.mk (hab.trans hbc)) _ (.inr rfl))}
    (hu : morphism A x y u ≠ 0) (hv : leftChain (U := U) y p r v ≠ 0)
    (hwu : S.Restricts (p.collarCylinder _ (.inr rfl) ∘ Y.cylinderIncl (subset_left hab hbc)) w u)
    (hwv : S.Restricts (p.collarIncl (hm' := .inr rfl) (subset_right hab hbc)) w v) :
    (λ_ _).inv ≫ (morphism A x y u ⊗ₘ leftChain y p r v) ≫ L.act x y hab hbc =
      leftChain x p r w :=
  (L.isGluingMap_act x y hab hbc).ofField (not_not.1 (ofField_eq_zero_iff.not.1 hu))
    (not_not.1 (ofField_eq_zero_iff.not.1 hv)) hwu hwv

/-- The actions on the modules are unique, those of families up to homotopy. -/
theorem act_eq_act (R R' : A.RightModule p r) (L L' : A.LeftModule p r) :
    (R.act = R'.act ∧ ∀ x, Nonempty (Homotopy (R.families x) (R'.families x))) ∧
      L.act = L'.act ∧ ∀ x, Nonempty (Homotopy (L.families x) (L'.families x)) :=
  ⟨BlobCategory.right_unique R R', BlobCategory.left_unique L L'⟩

end Gluing

/-! ### Balls -/

section Ball

variable {K : Type w} [CommRing K] {U : LocalRelations S K} {d : S.Field Y.bdry}
  {x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}} {J : OneBall} (A : U.BlobCategory d)
  (hY : Y.IsBall)

theorem nonempty_homotopy_ofField_iff {X : Manifold (n + 1)} (hX : X.IsBall)
    {C : Set (S.Field X.boundary)} (hC : C.Subsingleton) {u v : S.Field X} (hu : S.bd u ∈ C)
    (hv : S.bd v ∈ C) : Nonempty (Homotopy (U.ofField C u) (U.ofField C v)) ↔
      Finsupp.single u 1 - Finsupp.single v 1 ∈ U.rel X hX (S.bd u) := by
  obtain rfl := hC.eq_singleton_of_mem hu
  have h : U.chain (m := 0) {S.bd u} .ofIsEmpty u 0 - U.chain {S.bd u} .ofIsEmpty v 0 =
      PLBlobComplexSanity.ofFields U {S.bd u} (Finsupp.single u 1 - Finsupp.single v 1) := by
    simp [PLBlobComplexSanity.ofFields]
  refine StatementNotions.ChainPairing.nonempty_homotopy_unitHom_iff.trans ?_
  rw [h, PLBlobComplexSanity.range_d_of_isBall U hX]
  refine ⟨fun ⟨r, hr, hr'⟩ => ?_, Submodule.mem_map_of_mem⟩
  rwa [← PLBlobComplexSanity.ofFields_injOn U {S.bd u} (fun z hz => U.bd_eq_of_mem hr z hz)
    (sub_mem (Finsupp.single_mem_supported K _ hu) (Finsupp.single_mem_supported K _ hv)) hr']

/-- If `Y` is a ball, then two morphisms given by fields are homotopic if and only if the fields are
equivalent modulo local relations. -/
theorem nonempty_homotopy_iff [Nontrivial K] {u v : S.Field (Y.cylinder J)}
    (hu : morphism A x y u ≠ 0) (hv : morphism A x y v ≠ 0) :
    Nonempty (Homotopy (morphism A x y u) (morphism A x y v)) ↔
      Finsupp.single u 1 - Finsupp.single v 1 ∈
        U.rel _ (PLCollarSanity.isBall_cylinder hY J) (S.bd u) :=
  nonempty_homotopy_ofField_iff _ (subsingleton_boundaryConditions
    (fun _ => Y.mem_range_cylinder_incl.1) _ _ _) (not_not.1 (ofField_eq_zero_iff.not.1 hu))
      (not_not.1 (ofField_eq_zero_iff.not.1 hv))

end Ball

section Examples

variable {K : Type w} [Field K] {d : S.Field Y.bdry} {J : OneBall} (hY : Y.IsBall)

include hY in
/-- If `Y` is a ball, then the morphisms have no homology in positive degrees. -/
theorem exactAt {U : LocalRelations S K} (A : U.BlobCategory d)
    (x y : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) (m : ℕ) :
    (hom A x y J).ExactAt (m + 1) :=
  PLBlobComplexSanity.exactAt_of_isBall U (PLCollarSanity.isBall_cylinder hY J) _ m

include hY in
/-- **Existence**: over a field the cylinders on a ball of any dimension have a category of blob
complexes, for every system of fields and all local relations. -/
theorem nonempty_blobCategory_ball (U : LocalRelations S K) (d : S.Field Y.bdry) :
    Nonempty (U.BlobCategory d) := hY.nonempty_blobCategory U d

/-- If every combination of fields is a relation, then the cylinders on a ball have a category of
blob complexes. -/
theorem nonempty_blobCategory_all {n : ℕ} (S : SystemOfFields (n + 1)) (K : Type w) [Field K]
    {Y : Manifold n} (hY : Y.IsBall) (d : S.Field Y.bdry) :
    Nonempty ((LocalRelations.all S K).BlobCategory d) :=
  nonempty_blobCategory_of_isBall _ hY d fun _ _ _ _ _ _ _ _ _ _ _ h _ _ _ =>
    sub_mem (Finsupp.single_mem_supported K _ h) (Finsupp.single_mem_supported K _ rfl)

include hY in
/-- **Zero composition**: there is an A∞ category with the same morphisms that is not a category of
blob complexes. -/
theorem exists_ne_blobCategory (x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}) :
    ∃ A₀ : AInfinityCategory ((LocalRelations.all S K).cylinderComplex d),
      ∀ A : (LocalRelations.all S K).BlobCategory d, A.toAInfinityCategory ≠ A₀ := by
  obtain ⟨A₀, hA₀, -⟩ := AInfinityCategory.exists_zero
    (hom := (LocalRelations.all S K).cylinderComplex d)
    fun x y => nonempty_homotopy_all (PLCollarSanity.isBall_cylinder hY .unit) _
  refine ⟨A₀, fun A h => ?_⟩
  obtain ⟨e, he, -⟩ := A.exists_product_eq x (.mk zero_lt_one)
  obtain ⟨e', he', -⟩ := A.exists_product_eq x (.mk one_lt_two)
  refine ne_zero_of_isGluingMap (A.isGluingMap_comp x x x zero_lt_one one_lt_two)
    (bd_product_mem he) (bd_product_mem he') ?_
  rw [show A.comp = _ from h ▸ hA₀]
  rfl

variable (A : (LocalRelations.all S K).BlobCategory d) (p : BoundaryPart M Y) (r : S.Field p.rest)
  {x : {x : S.Field Y // S.Restricts Y.bdryIncl x d}} {a b : ℝ} {hab : a < b}

/-- **Zero action**: if there is a field on the manifold with a collar, then there is a right module
with the same complexes that is not a module of blob complexes. -/
theorem exists_ne_rightModule (hX : (p.collar .unit 0 (.inl rfl)).IsBall)
    {u : S.Field (p.collar (.mk hab) _ (.inl rfl))}
    (hu : rightChain (U := .all S K) x p r u ≠ 0) :
    ∃ R₀ : A.toAInfinityCategory.RightModule (BlobCategory.rightComplex _ d p r),
      ∀ R : A.RightModule p r, R.toRightModule ≠ R₀ := by
  obtain ⟨R₀, hR₀⟩ := A.toAInfinityCategory.exists_rightModule_zero
    (M := BlobCategory.rightComplex (LocalRelations.all S K) d p r)
    fun x => nonempty_homotopy_all hX _
  refine ⟨R₀, fun R h => ?_⟩
  obtain ⟨e, he, -⟩ := A.exists_product_eq x (.mk (lt_add_one b))
  refine ne_zero_of_isGluingMap (R.isGluingMap_act x x hab (lt_add_one b))
    (not_not.1 (ofField_eq_zero_iff.not.1 hu)) (bd_product_mem he) ?_
  rw [show R.act = _ from h ▸ hR₀]
  rfl

/-- The same for left modules. -/
theorem exists_ne_leftModule (hX : (p.collar .unit 1 (.inr rfl)).IsBall)
    {u : S.Field (p.collar (.mk hab) _ (.inr rfl))}
    (hu : leftChain (U := .all S K) x p r u ≠ 0) :
    ∃ L₀ : A.toAInfinityCategory.LeftModule (BlobCategory.leftComplex _ d p r),
      ∀ L : A.LeftModule p r, L.toLeftModule ≠ L₀ := by
  obtain ⟨L₀, hL₀⟩ := A.toAInfinityCategory.exists_leftModule_zero
    (M := BlobCategory.leftComplex (LocalRelations.all S K) d p r)
    fun x => nonempty_homotopy_all hX _
  refine ⟨L₀, fun L h => ?_⟩
  obtain ⟨e, he, -⟩ := A.exists_product_eq x (.mk (sub_one_lt a))
  refine ne_zero_of_isGluingMap (L.isGluingMap_act x x (sub_one_lt a) hab)
    (bd_product_mem he) (not_not.1 (ofField_eq_zero_iff.not.1 hu)) ?_
  rw [show L.act = _ from h ▸ hL₀]
  rfl

end Examples

/-! ### Maps to a space -/

section Maps

variable {K : Type w} [Field K] {T : Type} [TopologicalSpace T]

/-- For maps to a space modulo homotopy, the cylinders on a ball have a category of blob
complexes. -/
theorem nonempty_blobCategory_maps (hY : Y.IsBall) (d : (maps (n + 1) T).Field Y.bdry) :
    Nonempty ((homotopyRelations K T).BlobCategory d) :=
  PLBlob.nonempty_blobCategory_maps K d hY

/-- A cylinder on a ball, with collars at its end, gives a right module and a left module. -/
theorem exists_modules_maps (hY : Y.IsBall) (d : (maps (n + 1) T).Field Y.bdry) :
    ∃ p : BoundaryPart (Y.cylinder (.mk neg_one_lt_zero)) Y, ∀ r
      (A : (homotopyRelations K T).BlobCategory d), Nonempty (A.RightModule p r) ∧
        Nonempty (A.LeftModule p r) := by
  obtain ⟨p, hp⟩ := PLCollarSanity.exists_boundaryPart_cylinder Y (.mk neg_one_lt_zero)
  obtain ⟨e, -⟩ := PLCollarSanity.exists_homeo_cylinder neg_one_lt_zero zero_lt_one p (congrFun hp)
  have h : (p.collar .unit 0 (.inl rfl)).IsBall := (PLCollarSanity.isBall_cylinder hY _).map e.trans
  refine ⟨p, fun r A => ⟨nonempty_rightModule_maps p r A h, nonempty_leftModule_maps p r A ?_⟩⟩
  obtain ⟨f⟩ := nonempty_homeo_mirror p
  exact h.map f.trans

variable {d : (maps 1 T).Field (cubeManifold 0).bdry} {s t u : T}

variable (d t) in
/-- A point of `T`, as a field on a point. -/
def point : {x : (maps 1 T).Field (cubeManifold 0) //
    (maps 1 T).Restricts (cubeManifold 0).bdryIncl x d} :=
  ⟨⟨.const _ t, Nat.zero_le _⟩, funext fun y => ((PLCollarSanity.isEmpty_bdry _).false y).elim⟩

/-- The cylinder on a point is the unit interval. -/
def height : C((cubeManifold 0).cylinder .unit, unitInterval) :=
  ⟨(cubeManifold 0).cylinderHeight .unit, ((cubeManifold 0).isPL_cylinderHeight .unit).continuous⟩

/-- A path in `T`, as a field on the cylinder on a point. -/
def pathField (γ : Path s t) : (maps 1 T).Field ((cubeManifold 0).cylinder .unit) :=
  ⟨γ.toContinuousMap.comp height, le_rfl⟩

variable (A : (homotopyRelations K T).BlobCategory d)

/-- A path in `T`, as a morphism of the category of a point. -/
def ofPath (γ : Path s t) : 𝟙_ _ ⟶ hom A (point d s) (point d t) .unit :=
  morphism A _ _ (pathField γ)

theorem ofPath_ne_zero (γ : Path s t) : ofPath A γ ≠ 0 := by
  refine (morphism_ne_zero_iff A _ _).2 ⟨?_, ?_, ?_⟩
  · exact funext fun y => γ.source.symm
  · exact funext fun y => γ.target.symm
  · obtain ⟨z, hz⟩ := (maps 1 T).exists_restricts_product zero_lt_one
      (.inl ((cubeManifold 0).bdry.isProduct_cylinderProj .unit)) d
    exact ⟨z, hz, funext fun q => ((PLCollarSanity.isEmpty_bdry _).false
      ((cubeManifold 0).bdry.cylinderProj _ q)).elim⟩

/-- **The fundamental groupoid**: two paths are homotopic as morphisms if and only if they are
homotopic relative to the ends. -/
theorem nonempty_homotopy_ofPath_iff (γ γ' : Path s t) :
    Nonempty (Homotopy (ofPath A γ) (ofPath A γ')) ↔ γ.Homotopic γ' := by
  refine (nonempty_homotopy_iff A ⟨.refl _⟩ (ofPath_ne_zero A γ) (ofPath_ne_zero A γ')).trans
    ((sub_mem_iff _).trans ?_)
  have key {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] {f g : C(X, T)} {A : Set X}
      {B : Set Z} (h : f.HomotopicRel g A) (v : C(Z, X)) (hv : MapsTo v B A) :
      (f.comp v).HomotopicRel (g.comp v) B :=
    h.map fun F => ⟨F.toHomotopy.compContinuousMap v, fun t z hz => F.prop' t _ (hv hz)⟩
  have hend (q) : q ∈ range ((cubeManifold 0).cylinder .unit).incl ↔
      height q = 0 ∨ height q = 1 := by
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (PLCollarSanity.mem_range_incl_cylinder q).trans (or_congr_right (or_iff_left id))
  constructor
  · intro h
    exact key h ⟨fun t : unitInterval => ⟨Fin.cons t.1 0, t.2, fun i => i.elim0, fun i => i.elim0⟩,
      (continuous_pi (Fin.cases continuous_subtype_val fun i => i.elim0)).subtype_mk _⟩
        fun t ht => (hend _).2 ht
  · exact fun h => key h height fun q => (hend q).1

/-- Product morphisms are constant paths. -/
theorem product_eq_ofPath (t : T) : A.product (point d t) .unit = ofPath A (.refl t) :=
  product_eq A (S := maps 1 T) rfl

/-- The composition is the concatenation of paths. -/
theorem comp_ofPath (γ : Path s t) (γ' : Path t u) :
    ∃ (f : OneBall.unit ⟶ .mk one_half_pos) (g : OneBall.unit ⟶ .mk one_half_lt_one),
      (λ_ _).inv ≫ (ofPath A γ ≫ (cylinderComplex _ d _ _).map f ⊗ₘ
        ofPath A γ' ≫ (cylinderComplex _ d _ _).map g) ≫ A.comp (point d s) (point d t)
          (point d u) one_half_pos one_half_lt_one = ofPath A (γ.trans γ') := by
  obtain ⟨f, hf⟩ := exists_lowerHalf
  obtain ⟨g, hg⟩ := exists_upperHalf
  refine ⟨f, g, ?_⟩
  have key {X X' W : Manifold 1} (e : X.Homeo X') {i : X' → W} {w : (maps 1 T).Field W}
      {x : (maps 1 T).Field X} (h : ∀ q, x.1 q = w.1 (i (e q))) :
      (maps 1 T).Restricts i w ((maps 1 T).map e x) := by
    have := (maps 1 T).restricts_comp (f := i ∘ e) (x := w) (funext h)
      ((maps 1 T).restricts_map_symm e x)
    exact (funext fun q => congrArg i (e.apply_symm_apply q) : (i ∘ e) ∘ e.symm = i) ▸ this
  refine (congrArg₂ (fun a b => (λ_ _).inv ≫ (a ⊗ₘ b) ≫ _)
    (morphism_comp_map A (ofPath_ne_zero A γ) f)
    (morphism_comp_map A (ofPath_ne_zero A γ') g)).trans
      (comp_morphism A (morphism_map_ne_zero A (ofPath_ne_zero A γ) f)
        (morphism_map_ne_zero A (ofPath_ne_zero A γ') g) (key _ fun q => ?_) (key _ fun q => ?_))
  · have h := hf (height q)
    refine Eq.symm ((Path.trans_apply ..).trans ((dif_pos ?_).trans (congrArg γ (Subtype.ext ?_))))
    · exact h.trans_le (div_le_div_of_nonneg_right q.2.1.2 zero_le_two)
    · exact (congrArg (2 * ·) h).trans (mul_div_cancel₀ _ two_ne_zero)
  · have h := hg (height q)
    refine Eq.symm ((Path.trans_apply ..).trans ?_)
    split_ifs with h'
    · have h0 : (height q : ℝ) ≤ 0 := by linarith [h.symm.trans_le h']
      replace h0 : height q = 0 := Subtype.ext (h0.antisymm q.2.1.1)
      have h1 : γ' (height q) = t := h0 ▸ γ'.source
      refine Eq.trans (congrArg γ (Subtype.ext ?_)) (γ.target.trans h1.symm)
      exact (congrArg (2 * ·) h).trans (by simp [h0])
    · exact congrArg γ' (Subtype.ext ((congrArg (2 * · - 1) h).trans (by ring)))

end Maps

end PLBlob.PLBlobCategorySanity

end
