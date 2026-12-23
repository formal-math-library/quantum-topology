/-
The functor on disjoint unions of disks that an algebra over the disks determines.
-/
import Canon.Lemmas.Links2.DiskOpens.Components
import Canon.Published2.DiskOpens
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Algebras over the open disks in a space

The open disks in a space `M` are the colours of an operad: there is one operation from the disks
`V₁, …, Vₖ` to the disk `W` when they are pairwise disjoint and lie in `W`, and none otherwise.  An
algebra over this operad in a symmetric monoidal category assigns an object to every disk and a
morphism from a tensor product to every operation.  The same data are a symmetric monoidal functor
on the finite families of disks.  The topological chiral homology of `M` with coefficients in the
algebra is the colimit of a functor on the disjoint unions of disks in `M`.

## Main definitions

* `Published2.OpenDisks n M`: the symmetric monoidal category of finite families of `n`-dimensional
  open disks in `M`.
* `Published2.OpenDisks.diagram A`: the functor that the algebra `A` determines on the partially
  ordered set of disjoint unions of disks.
-/

universe v w u

open CategoryTheory MonoidalCategory TopologicalSpace

namespace Published2

/-- The open subset `U` of a space is an open disk: it is homeomorphic to `ℝⁿ`. -/
def OpenDisks.IsDisk (n : ℕ) {M : Type u} [TopologicalSpace M] (U : Opens M) : Prop :=
  Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n))

/-- The finite families of open disks of dimension `n` in the space `M`.  The disks may overlap. -/
def OpenDisks (n : ℕ) (M : Type u) [TopologicalSpace M] : Type (u + 1) :=
  (ι : {ι : Type u // Finite ι}) × (ι.1 → {U : Opens M // OpenDisks.IsDisk n U})

namespace OpenDisks

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- The family with the given disks. -/
def mk (ι : Type u) [h : Finite ι] (disk : ι → Opens M) (hd : ∀ i, IsDisk n (disk i)) :
    OpenDisks n M :=
  ⟨⟨ι, h⟩, fun i => ⟨disk i, hd i⟩⟩

/-- The index set of a family. -/
abbrev index (X : OpenDisks n M) : Type u :=
  X.1.1

/-- The disks of a family. -/
abbrev disk (X : OpenDisks n M) (i : X.index) : Opens M :=
  (X.2 i).1

variable {X X' Y Y' Z : OpenDisks n M}

/-- The map `f` gives one operation for each disk of `Y`: every disk of `X` lies in the disk of `Y`
that `f` assigns to it, and different disks with the same value are disjoint. -/
def IsOperation (X Y : OpenDisks n M) (f : X.index → Y.index) : Prop :=
  (∀ i, X.disk i ≤ Y.disk (f i)) ∧ ∀ i j, i ≠ j → f i = f j → Disjoint (X.disk i) (X.disk j)

/-- A bijection that keeps the disks gives operations. -/
theorem IsOperation.of_equiv (e : X.index ≃ Y.index) (h : ∀ i, Y.disk (e i) = X.disk i) :
    IsOperation X Y e :=
  ⟨fun i => (h i).ge, fun _ _ hij he => absurd (e.injective he) hij⟩

/-- Operations can be composed. -/
theorem IsOperation.comp {f : X.index → Y.index} {g : Y.index → Z.index} (hf : IsOperation X Y f)
    (hg : IsOperation Y Z g) : IsOperation X Z (g ∘ f) := by
  refine ⟨fun i => (hf.1 i).trans (hg.1 _), fun i j hij h => ?_⟩
  by_cases h' : f i = f j
  · exact hf.2 i j hij h'
  · exact (hg.2 _ _ h' h).mono (hf.1 i) (hf.1 j)

/-- The category of finite families of disks.  A morphism consists of one operation for each disk of
the second family. -/
instance : Category (OpenDisks n M) where
  Hom X Y := {f : X.index → Y.index // IsOperation X Y f}
  id X := ⟨id, .of_equiv (.refl _) fun _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, f.2.comp g.2⟩

/-- Morphisms with the same map of the index sets are equal. -/
@[ext]
theorem hom_ext {f g : X ⟶ Y} (h : ∀ i, f.1 i = g.1 i) : f = g :=
  Subtype.ext (funext h)

/-- A bijection of the index sets that keeps the disks is an isomorphism. -/
def isoMk (e : X.index ≃ Y.index) (h : ∀ i, Y.disk (e i) = X.disk i) : X ≅ Y where
  hom := ⟨e, .of_equiv e h⟩
  inv := ⟨e.symm, .of_equiv e.symm fun i => by simpa using (h (e.symm i)).symm⟩
  hom_inv_id := hom_ext e.symm_apply_apply
  inv_hom_id := hom_ext e.apply_symm_apply

/-- Two families together. -/
def sum (X Y : OpenDisks n M) : OpenDisks n M :=
  have := X.1.2
  have := Y.1.2
  mk (X.index ⊕ Y.index) (Sum.elim X.disk Y.disk) (Sum.rec (fun i => (X.2 i).2) fun i => (Y.2 i).2)

/-- The operations of two morphisms together. -/
theorem IsOperation.sum {f : X.index → X'.index} {g : Y.index → Y'.index}
    (hf : IsOperation X X' f) (hg : IsOperation Y Y' g) :
    IsOperation (X.sum Y) (X'.sum Y') (Sum.map f g) := by
  refine ⟨Sum.rec hf.1 hg.1, ?_⟩
  rintro (i | i) (j | j) hij h
  exacts [hf.2 i j (fun e => hij (e ▸ rfl)) (Sum.inl_injective h), (nomatch h), (nomatch h),
    hg.2 i j (fun e => hij (e ▸ rfl)) (Sum.inr_injective h)]

/-- Two morphisms together. -/
def sumMap (f : X ⟶ X') (g : Y ⟶ Y') : X.sum Y ⟶ X'.sum Y' :=
  ⟨Sum.map f.1 g.1, f.2.sum g.2⟩

/-- The tensor product of two families consists of the disks of both. -/
instance : MonoidalCategory (OpenDisks n M) where
  tensorObj := sum
  whiskerLeft X _ _ f := sumMap (𝟙 X) f
  whiskerRight f Y := sumMap f (𝟙 Y)
  tensorHom := sumMap
  tensorUnit := mk PEmpty nofun nofun
  associator X Y Z := isoMk (Equiv.sumAssoc X.index Y.index Z.index)
    (by rintro ((_ | _) | _) <;> rfl)
  leftUnitor X := isoMk (Equiv.emptySum PEmpty X.index) (Sum.rec nofun fun _ => rfl)
  rightUnitor X := isoMk (Equiv.sumEmpty X.index PEmpty) (Sum.rec (fun _ => rfl) nofun)
  tensorHom_def _ _ := by ext (_ | _) <;> rfl
  id_tensorHom_id _ _ := by ext (_ | _) <;> rfl
  tensorHom_comp_tensorHom _ _ _ _ := by ext (_ | _) <;> rfl
  whiskerLeft_id _ _ := by ext (_ | _) <;> rfl
  id_whiskerRight _ _ := by ext (_ | _) <;> rfl
  associator_naturality _ _ _ := by ext ((_ | _) | _) <;> rfl
  leftUnitor_naturality _ := hom_ext (Sum.rec nofun fun _ => rfl)
  rightUnitor_naturality _ := hom_ext (Sum.rec (fun _ => rfl) nofun)
  pentagon _ _ _ _ := by ext (((_ | _) | _) | _) <;> rfl
  triangle _ _ := hom_ext (Sum.rec (Sum.rec (fun _ => rfl) nofun) fun _ => rfl)

/-- The tensor product of families is symmetric. -/
instance : SymmetricCategory (OpenDisks n M) where
  braiding X Y := isoMk (Equiv.sumComm X.index Y.index) (by rintro (_ | _) <;> rfl)
  braiding_naturality_right _ _ _ _ := by ext (_ | _) <;> rfl
  braiding_naturality_left _ _ := by ext (_ | _) <;> rfl
  hexagon_forward _ _ _ := by ext ((_ | _) | _) <;> rfl
  hexagon_reverse _ _ _ := by ext (_ | (_ | _)) <;> rfl
  symmetry _ _ := by ext (_ | _) <;> rfl

/-- The component `c` of the disjoint union of disks `U`, as an open subset of the space. -/
def component (U : DiskOpens.diskUnions n M) (c : ConnectedComponents U.1) : Opens M :=
  ⟨Subtype.val '' {x : U.1 | (x : ConnectedComponents U.1) = c},
    U.1.isOpen.isOpenMap_subtype_val _ (U.2.isOpen_component c)⟩

/-- The components are disks. -/
theorem isDisk_component (U : DiskOpens.diskUnions n M) (c : ConnectedComponents U.1) :
    IsDisk n (component U c) :=
  (U.2.nonempty_homeomorph_component c).map
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).symm.trans

/-- The disks of the disjoint union of disks `U`: its connected components. -/
def ofUnion (U : DiskOpens.diskUnions n M) : OpenDisks n M :=
  have := U.2.finite_connectedComponents
  mk (ConnectedComponents U.1) (component U) (isDisk_component U)

/-- An inclusion of disjoint unions of disks gives operations. -/
theorem isOperation_inclusion {U V : DiskOpens.diskUnions n M} (h : U ≤ V) :
    IsOperation (ofUnion U) (ofUnion V) (continuous_inclusion h).connectedComponentsMap := by
  constructor
  · rintro c _ ⟨x, rfl, rfl⟩
    exact ⟨Set.inclusion h x, rfl, rfl⟩
  · refine fun c d hcd _ => Opens.coe_disjoint.1 (Set.disjoint_left.2 fun z => ?_)
    rintro ⟨x, rfl, rfl⟩ ⟨y, rfl, hxy⟩
    exact hcd (congrArg _ (Subtype.ext hxy.symm))

/-- The functor from the disjoint unions of disks to the families of disks that sends a disjoint
union to its disks. -/
def components (n : ℕ) (M : Type u) [TopologicalSpace M] :
    DiskOpens.diskUnions n M ⥤ OpenDisks n M where
  obj := ofUnion
  map h := ⟨_, isOperation_inclusion (leOfHom h)⟩
  map_id _ := hom_ext (ConnectedComponents.surjective_coe.forall.2 fun _ => rfl)
  map_comp _ _ := hom_ext (ConnectedComponents.surjective_coe.forall.2 fun _ => rfl)

/-- The **functor `θ` of an algebra over the disks** in `M`.  Let `A` be an algebra over the operad
of open disks in `M` with values in a symmetric monoidal category `V`.  The functor is defined on
the partially ordered set of the finite disjoint unions of disks in `M` and sends the union of
pairwise disjoint disks `V₁, …, Vₖ` to `A(V₁) ⊗ ⋯ ⊗ A(Vₖ)`.  An inclusion of one union in another
goes to the tensor product of the operations of `A`, one for each disk of the larger union.

See more: lurie-ha p.973
See more: standard textbooks
Convention: `A` is given by the symmetric monoidal functor on finite families of disks that it determines, whose value at `V₁, …, Vₖ` is `A(V₁) ⊗ ⋯ ⊗ A(Vₖ)`; `V` is an ordinary category, `M` is any space, and `A` need not be locally constant. -/
def diagram {V : Type v} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
    (A : OpenDisks n M ⥤ V) [A.Braided] : DiskOpens.diskUnions n M ⥤ V :=
  components n M ⋙ A

end OpenDisks

end Published2
