import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Data.Countable.Small
import Mathlib.Logic.Small.Set

/-!
# Small subdiagrams closed under finitary rules

Let `D` be a diagram of simplicial sets on a small category. A rule takes finitely many maps from
finite simplicial sets into levels of `D` and returns a `w`-small family of simplices. Every
`w`-small family of simplices is contained in a `w`-small subdiagram closed under given rules:
apply the rules and the maps of the diagram countably often. For `w = 0` this gives subdiagrams
with small sets of simplices that contain given cells and witnesses for prescribed finitary
properties, whatever the universe of `D` is.

## Main definitions and results

* `BraidedDualizability.BrTensModel.Small.Rules`
* `BraidedDualizability.BrTensModel.Small.Subdiagram`
* `BraidedDualizability.BrTensModel.Small.exists_small_closed`
* `BraidedDualizability.BrTensModel.Small.exists_shrink`
-/

universe w v

open CategoryTheory Simplicial Opposite SSet.modelCategoryQuillen

namespace BraidedDualizability.BrTensModel.Small

variable {J : Type} [SmallCategory J] {D : J ⥤ SSet.{v}}

variable (D) in
/-- A family of sets of simplices of a diagram of simplicial sets. -/
abbrev Family := ∀ (j : J) (m : SimplexCategoryᵒᵖ), Set ((D.obj j).obj m)

/-- A family with small sets of simplices. -/
def Family.IsSmall (T : Family D) : Prop :=
  ∀ j m, _root_.Small.{w} (T j m)

/-- The images of the simplices of a family under all maps of the diagram and all simplicial
maps. -/
def Family.gen (T : Family D) : Family D := fun j m =>
  Set.range fun p : Σ (j' : J) (m' : SimplexCategoryᵒᵖ), ((j' ⟶ j) × (m' ⟶ m)) × T j' m' =>
    (D.obj j).map p.2.2.1.2 ((D.map p.2.2.1.1).app _ p.2.2.2.1)

/-- A family is contained in the family of its images. -/
theorem Family.subset_gen (T : Family D) (j : J) (m : SimplexCategoryᵒᵖ) :
    T j m ⊆ T.gen j m := fun x hx =>
  ⟨⟨j, m, (𝟙 j, 𝟙 m), ⟨x, hx⟩⟩, by simp⟩

/-- The family of images is closed under the simplicial maps. -/
theorem Family.map_mem_gen (T : Family D) {j : J} {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m')
    {x : (D.obj j).obj m} (hx : x ∈ T.gen j m) : (D.obj j).map g x ∈ T.gen j m' := by
  obtain ⟨⟨j', m₀, ⟨f, g₀⟩, y⟩, rfl⟩ := hx
  exact ⟨⟨j', m₀, (f, g₀ ≫ g), y⟩, by simp⟩

/-- The family of images is closed under the maps of the diagram. -/
theorem Family.app_mem_gen (T : Family D) {j j' : J} (f : j ⟶ j') {m : SimplexCategoryᵒᵖ}
    {x : (D.obj j).obj m} (hx : x ∈ T.gen j m) : (D.map f).app m x ∈ T.gen j' m := by
  obtain ⟨⟨j₀, m₀, ⟨f₀, g₀⟩, y⟩, rfl⟩ := hx
  refine ⟨⟨j₀, m₀, (f₀ ≫ f, g₀), y⟩, ?_⟩
  dsimp only
  rw [NatTrans.naturality_apply (D.map f) g₀, D.map_comp]
  rfl

/-- The images of a small family form a small family. -/
theorem Family.IsSmall.gen {T : Family D} (hT : T.IsSmall.{w}) : T.gen.IsSmall.{w} := by
  intro j m
  have : ∀ j m, _root_.Small.{w} (T j m) := hT
  dsimp only [Family.gen]
  infer_instance

/-- A map into a level of the diagram whose simplices lie in a family. -/
def Lands (T : Family D) {j : J} {A : SSet.{v}} (b : A ⟶ D.obj j) : Prop :=
  ∀ m x, b.app m x ∈ T j m

/-- The maps from a finite simplicial set that land in a small family form a small set. -/
theorem small_lands {T : Family D} (hT : T.IsSmall.{w}) (j : J) (A : SSet.{v}) [A.Finite] :
    _root_.Small.{w} {b : A ⟶ D.obj j // Lands T b} := by
  have : ∀ j m, _root_.Small.{w} (T j m) := hT
  refine small_of_injective (β := ∀ m : SimplexCategoryᵒᵖ, A.obj m → T j m)
    (f := fun b m x => ⟨b.1.app m x, b.2 m x⟩) fun b b' h => Subtype.ext ?_
  ext m x
  exact congrArg Subtype.val (congrFun (congrFun h m) x)

/-- The simplices given by a set of maps from a simplex, with their images. -/
def simplexFamily {j₀ : J} {n : ℕ} (s : Set (Δ[n] ⟶ D.obj j₀)) : Family D := fun j m =>
  Set.range fun p : ((j₀ ⟶ j) × (op ⦋n⦌ ⟶ m)) × s =>
    (D.obj j).map p.1.2 ((D.map p.1.1).app _ (SSet.yonedaEquiv p.2.1))

/-- A small set of maps from a simplex gives a small family. -/
theorem isSmall_simplexFamily {j₀ : J} {n : ℕ} (s : Set (Δ[n] ⟶ D.obj j₀)) [_root_.Small.{w} s] :
    (simplexFamily s).IsSmall.{w} := fun j m => by
  dsimp only [simplexFamily]
  infer_instance

/-- The simplex of a map in the set belongs to the family. -/
theorem yonedaEquiv_mem_simplexFamily {j₀ : J} {n : ℕ} {s : Set (Δ[n] ⟶ D.obj j₀)}
    {σ : Δ[n] ⟶ D.obj j₀} (h : σ ∈ s) : SSet.yonedaEquiv σ ∈ simplexFamily s j₀ (op ⦋n⦌) :=
  ⟨((𝟙 _, 𝟙 _), ⟨σ, h⟩), by simp⟩

variable (D) in
/-- Rules that send finitely many maps from finite simplicial sets into levels of the diagram to a
small family of simplices. -/
structure Rules where
  /-- The shapes of the rules. -/
  Shape : Type
  /-- The number of arguments. -/
  arity : Shape → ℕ
  /-- The level in which an argument lies. -/
  src (q : Shape) : Fin (arity q) → J
  /-- The source of an argument. -/
  dom (q : Shape) : Fin (arity q) → SSet.{v}
  /-- The sources are finite simplicial sets. -/
  finite (q : Shape) (i : Fin (arity q)) : (dom q i).Finite
  /-- The simplices returned. -/
  out (q : Shape) : (∀ i, dom q i ⟶ D.obj (src q i)) → Family D
  /-- The families returned are small. -/
  isSmall_out (q : Shape) (p : ∀ i, dom q i ⟶ D.obj (src q i)) : (out q p).IsSmall.{w}

/-- The simplices that one application of the rules to a family returns. -/
def Rules.step (ρ : Rules.{w} D) (T : Family D) : Family D := fun j m =>
  ⋃ (p : Σ q : ρ.Shape, ∀ i, {b : ρ.dom q i ⟶ D.obj (ρ.src q i) // Lands T b}),
    ρ.out p.1 (fun i => (p.2 i).1) j m

/-- The stages of the closure of a family under rules. -/
def Rules.stage (ρ : Rules.{w} D) (T : Family D) : ℕ → Family D
  | 0 => T.gen
  | t + 1 => Family.gen fun j m => ρ.stage T t j m ∪ ρ.step (ρ.stage T t) j m

/-- The stages of a small family are small. -/
theorem Rules.isSmall_stage (ρ : Rules.{w} D) {T : Family D} (hT : T.IsSmall.{w}) :
    ∀ t, (ρ.stage T t).IsSmall.{w}
  | 0 => hT.gen
  | t + 1 => by
    refine Family.IsSmall.gen fun j m => ?_
    have h := ρ.isSmall_stage hT t
    have : _root_.Small.{w} (ρ.stage T t j m) := h j m
    have := fun (q : ρ.Shape) (i : Fin (ρ.arity q)) =>
      have := ρ.finite q i
      small_lands h (ρ.src q i) (ρ.dom q i)
    have := fun (q : ρ.Shape) (p : ∀ i, ρ.dom q i ⟶ D.obj (ρ.src q i)) =>
      ρ.isSmall_out q p j m
    have : _root_.Small.{w} (ρ.step (ρ.stage T t) j m) := by
      dsimp only [Rules.step]
      infer_instance
    infer_instance

/-- The stages increase. -/
theorem Rules.stage_mono (ρ : Rules.{w} D) (T : Family D) {s t : ℕ} (h : s ≤ t) (j : J)
    (m : SimplexCategoryᵒᵖ) : ρ.stage T s j m ⊆ ρ.stage T t j m := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact fun x hx => Family.subset_gen _ j m (Or.inl (ih hx))

/-- Every stage is closed under the simplicial maps. -/
theorem Rules.map_mem_stage (ρ : Rules.{w} D) (T : Family D) : ∀ (t : ℕ) {j : J}
    {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') {x : (D.obj j).obj m}, x ∈ ρ.stage T t j m →
      (D.obj j).map g x ∈ ρ.stage T t j m'
  | 0, _, _, _, g, _, hx => Family.map_mem_gen _ g hx
  | _ + 1, _, _, _, g, _, hx => Family.map_mem_gen _ g hx

/-- Every stage is closed under the maps of the diagram. -/
theorem Rules.app_mem_stage (ρ : Rules.{w} D) (T : Family D) : ∀ (t : ℕ) {j j' : J} (f : j ⟶ j')
    {m : SimplexCategoryᵒᵖ} {x : (D.obj j).obj m}, x ∈ ρ.stage T t j m →
      (D.map f).app m x ∈ ρ.stage T t j' m
  | 0, _, _, f, _, _, hx => Family.app_mem_gen _ f hx
  | _ + 1, _, _, f, _, _, hx => Family.app_mem_gen _ f hx

variable (D) in
/-- A subdiagram: subcomplexes of the levels, preserved by the maps of the diagram. -/
structure Subdiagram where
  /-- The subcomplexes. -/
  sub (j : J) : (D.obj j).Subcomplex
  /-- The maps of the diagram preserve them. -/
  app_mem {j j' : J} (f : j ⟶ j') {m : SimplexCategoryᵒᵖ} {x : (D.obj j).obj m}
    (hx : x ∈ (sub j).obj m) : (D.map f).app m x ∈ (sub j').obj m

/-- The sets of simplices of a subdiagram. -/
def Subdiagram.family (K : Subdiagram D) : Family D := fun j m => (K.sub j).obj m

/-- A subdiagram as a diagram. -/
def Subdiagram.diagram (K : Subdiagram D) : J ⥤ SSet.{v} where
  obj j := K.sub j
  map f := SSet.Subcomplex.lift ((K.sub _).ι ≫ D.map f) (by
    rintro m _ ⟨x, rfl⟩
    exact K.app_mem f x.2)
  map_id j := by
    ext m x
    apply Subtype.ext
    simp only [D.map_id]
    rfl
  map_comp f g := by
    ext m x
    apply Subtype.ext
    simp only [D.map_comp]
    rfl

/-- The inclusion of a subdiagram. -/
def Subdiagram.ι (K : Subdiagram D) : K.diagram ⟶ D where
  app j := (K.sub j).ι

/-- A map from a simplex whose simplex lies in a subdiagram is a map into it. -/
theorem Subdiagram.exists_lift (K : Subdiagram D) {j : J} {n : ℕ} (σ : Δ[n] ⟶ D.obj j)
    (h : SSet.yonedaEquiv σ ∈ (K.sub j).obj (op ⦋n⦌)) :
    ∃ τ : Δ[n] ⟶ (K.sub j : SSet), τ ≫ (K.sub j).ι = σ := by
  refine ⟨SSet.yonedaEquiv.symm ⟨_, h⟩, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp]
  exact congrArg ((K.sub j).ι.app _) (Equiv.apply_symm_apply _ _)

/-- A subdiagram with a filler in it for each horn in it consists of Kan complexes. -/
theorem Subdiagram.kanComplex (K : Subdiagram D) (j : J)
    (h : ∀ (n : ℕ) (i : Fin (n + 2)) (b : (Λ[n + 1, i] : SSet.{v}) ⟶ D.obj j),
      Lands K.family b → ∃ σ : Δ[n + 1] ⟶ D.obj j,
        (Λ[n + 1, i] : (Δ[n + 1] : SSet.{v}).Subcomplex).ι ≫ σ = b ∧
          SSet.yonedaEquiv σ ∈ (K.sub j).obj (op ⦋n + 1⦌)) :
    SSet.KanComplex (K.sub j : SSet) := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  obtain ⟨b, hb⟩ := hf.exists_desc
  obtain ⟨σ, hσ, hσK⟩ := h n i (b ≫ (K.sub j).ι) fun m x => (b.app m x).2
  obtain ⟨φ, hφ⟩ := K.exists_lift σ hσK
  refine ⟨φ, fun k hk => ?_⟩
  rw [← cancel_mono (K.sub j).ι, Category.assoc, hφ, ← SSet.horn.ι_ι i k hk, Category.assoc, hσ,
    ← Category.assoc, hb]

/-- Every small family of simplices lies in a small subdiagram closed under given rules. -/
theorem exists_small_closed (ρ : Rules.{w} D) (T : Family D) (hT : T.IsSmall.{w}) :
    ∃ K : Subdiagram D, K.family.IsSmall.{w} ∧ (∀ j m, T j m ⊆ (K.sub j).obj m) ∧
      ∀ (q : ρ.Shape) (p : ∀ i, ρ.dom q i ⟶ D.obj (ρ.src q i)),
        (∀ i, Lands K.family (p i)) → ∀ j m, ρ.out q p j m ⊆ (K.sub j).obj m := by
  let K : Subdiagram D :=
    { sub := fun j =>
        { obj := fun m => ⋃ t, ρ.stage T t j m
          map := fun g x hx => by
            obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
            exact Set.mem_iUnion.2 ⟨t, ρ.map_mem_stage T t g ht⟩ }
      app_mem := fun f m x hx => by
        obtain ⟨t, ht⟩ := Set.mem_iUnion.1 hx
        exact Set.mem_iUnion.2 ⟨t, ρ.app_mem_stage T t f ht⟩ }
  have lands : ∀ {j : J} {A : SSet.{v}} [A.Finite] (b : A ⟶ D.obj j), Lands K.family b →
      ∃ t, Lands (ρ.stage T t) b := by
    intro j A _ b hb
    have hx : ∀ x : A.N, ∃ t, b.app _ x.simplex ∈ ρ.stage T t j _ := fun x =>
      Set.mem_iUnion.1 (hb _ _)
    choose t ht using hx
    obtain ⟨N, hN⟩ := Finite.exists_le t
    refine ⟨N, fun ⟨m⟩ x => ?_⟩
    induction m using SimplexCategory.rec with | _ n => ?_
    obtain ⟨d, f, hf, y, rfl⟩ := A.exists_nonDegenerate x
    rw [NatTrans.naturality_apply b f.op]
    exact ρ.map_mem_stage T N f.op
      (ρ.stage_mono T (hN _) j _ (ht (SSet.N.mk _ y.property)))
  refine ⟨K, fun j m => ?_, fun j m x hx => ?_, fun q p hp j m x hx => ?_⟩
  · have := fun t => ρ.isSmall_stage hT t j m
    change _root_.Small.{w} (⋃ t, ρ.stage T t j m : Set _)
    infer_instance
  · exact Set.mem_iUnion.2 ⟨0, Family.subset_gen _ j m hx⟩
  · have ht : ∀ i, ∃ t, Lands (ρ.stage T t) (p i) := fun i =>
      have := ρ.finite q i
      lands (p i) (hp i)
    choose t ht using ht
    obtain ⟨N, hN⟩ := Finite.exists_le t
    refine Set.mem_iUnion.2 ⟨N + 1, Family.subset_gen _ j m (Or.inr (Set.mem_iUnion.2
      ⟨⟨q, fun i => ⟨p i, fun m' y => ρ.stage_mono T (hN i) _ _ (ht i m' y)⟩⟩, hx⟩))⟩

/-- A simplicial set whose lift to a larger universe is a Kan complex is a Kan complex. -/
theorem kanComplex_of_ulift (X : SSet.{w})
    [SSet.KanComplex (SSet.uliftFunctor.{v}.obj X)] : SSet.KanComplex X := by
  rw [SSet.KanComplex.iff]
  intro n i f hf
  let g : ∀ (j : Fin (n + 2)) (_ : j ≠ i), Δ[n] ⟶ SSet.uliftFunctor.{v}.obj X := fun j hj =>
    SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv (f j hj)⟩
  have hg : SSet.horn.IsCompatible g := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j k hj hk hjk
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp]
      refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans
        (Eq.trans ?_ (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).symm)
      have := congrArg SSet.yonedaEquiv (hf j k hj hk hjk)
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at this
      exact congrArg ULift.up this
  obtain ⟨φ, hφ⟩ := SSet.KanComplex.iff.1 inferInstance g hg
  refine ⟨SSet.yonedaEquiv.symm
    (SSet.yonedaEquiv φ : (SSet.uliftFunctor.{v}.obj X) _⦋n + 1⦌).down, fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
  refine (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)).trans ?_
  have := congrArg SSet.yonedaEquiv (hφ j hj)
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at this
  exact congrArg ULift.down (this.trans (Equiv.apply_symm_apply SSet.yonedaEquiv _))

/-- A diagram with small sets of simplices is the lift of a diagram in the smaller universe, with
Kan levels where the given one has them. -/
theorem exists_shrink (E : J ⥤ SSet.{max w v}) (hE : ∀ j m, _root_.Small.{w} ((E.obj j).obj m)) :
    ∃ (E₀ : J ⥤ SSet.{w}) (_ : E₀ ⋙ SSet.uliftFunctor.{v} ≅ E),
      ∀ j, SSet.KanComplex (E.obj j) → SSet.KanComplex (E₀.obj j) := by
  let E₀ : J ⥤ SSet.{w} :=
    { obj := fun j =>
        { obj := fun m => Shrink.{w} ((E.obj j).obj m)
          map := fun g => ↾fun x => equivShrink _ ((E.obj j).map g ((equivShrink _).symm x))
          map_id := fun m => ConcreteCategory.hom_ext _ _ fun x => by simp
          map_comp := fun g g' => ConcreteCategory.hom_ext _ _ fun x => by simp }
      map := fun f =>
        { app := fun m => ↾fun x => equivShrink _ ((E.map f).app m ((equivShrink _).symm x))
          naturality := fun _ _ g => ConcreteCategory.hom_ext _ _ fun x => by
            simp [NatTrans.naturality_apply] }
      map_id := fun j => by
        ext m x
        simp
      map_comp := fun f g => by
        ext m x
        simp }
  let e : ∀ j, SSet.uliftFunctor.{v}.obj (E₀.obj j) ≅ E.obj j := fun j =>
    NatIso.ofComponents
      (fun m => (Equiv.ulift.trans (equivShrink ((E.obj j).obj m)).symm).toIso)
      fun g => ConcreteCategory.hom_ext _ _ fun x => (equivShrink _).symm_apply_apply _
  refine ⟨E₀, NatIso.ofComponents e fun f => by
    ext m x
    exact (equivShrink _).symm_apply_apply _, fun j hj => ?_⟩
  have : SSet.KanComplex (E.obj j) := hj
  have : SSet.KanComplex (SSet.uliftFunctor.{v}.obj (E₀.obj j)) :=
    HomotopicalAlgebra.isFibrant_of_fibration (e j).hom
  exact kanComplex_of_ulift.{w, v} _

end BraidedDualizability.BrTensModel.Small
